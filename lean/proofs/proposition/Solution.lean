import Target

private def CycleCompletion.sumLabels {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  S.sum fun v => v.val + 1

private def CycleCompletion.total (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (i + 1)

private theorem CycleCompletion.total_eq (n : ℕ) :
    CycleCompletion.total n = n * (n + 1) / 2 := by
  have h := Finset.sum_range_id (n + 1)
  rw [Finset.sum_range_succ'] at h
  simpa [CycleCompletion.total, Nat.mul_comm] using h

private theorem CycleCompletion.subsetSum (n k : ℕ) (hk : k ≤ CycleCompletion.total n) :
    ∃ S : Finset (Fin n), CycleCompletion.sumLabels S = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa [CycleCompletion.total] using hk
    subst k
    exact ⟨∅, by simp [CycleCompletion.sumLabels]⟩
  | succ n ih =>
    have step : CycleCompletion.total (n + 1) = CycleCompletion.total n + (n + 1) :=
      Finset.sum_range_succ (fun i : ℕ => i + 1) n
    have hn : n ≤ CycleCompletion.total n := by
      calc
        n = ∑ _i ∈ Finset.range n, 1 := by simp
        _ ≤ CycleCompletion.total n := Finset.sum_le_sum (fun i _ => by omega)
    have mapSum (S : Finset (Fin n)) :
        CycleCompletion.sumLabels (S.map Fin.castSuccEmb) = CycleCompletion.sumLabels S := by
      simp [CycleCompletion.sumLabels, Finset.sum_map]
    by_cases h : k ≤ CycleCompletion.total n
    · obtain ⟨S, hS⟩ := ih k h
      exact ⟨S.map Fin.castSuccEmb, (mapSum S).trans hS⟩
    · obtain ⟨S, hS⟩ := ih (k - (n + 1)) (by omega)
      have hlast : Fin.last n ∉ S.map Fin.castSuccEmb := by
        intro hm
        obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
        have hval : v.val = n := congrArg Fin.val hv
        exact (Nat.ne_of_lt v.isLt) hval
      refine ⟨insert (Fin.last n) (S.map Fin.castSuccEmb), ?_⟩
      change (insert (Fin.last n) (S.map Fin.castSuccEmb)).sum _ = k
      rw [Finset.sum_insert hlast]
      change n + 1 + CycleCompletion.sumLabels (S.map Fin.castSuccEmb) = k
      rw [mapSum, hS]
      omega

private def CycleCompletion.covers {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k ∈ Finset.Icc 1 (CycleCompletion.total n),
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (G.induce (S : Set (Fin n))).Connected ∧ CycleCompletion.sumLabels S = k

private instance CycleCompletion.decCovers {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Decidable (CycleCompletion.covers G) := by
  unfold CycleCompletion.covers
  infer_instance

private theorem CycleCompletion.top_covers (n : ℕ) :
    CycleCompletion.covers (⊤ : SimpleGraph (Fin n)) := by
  intro k hk
  obtain ⟨hpos, hbound⟩ := Finset.mem_Icc.mp hk
  obtain ⟨S, hS⟩ := CycleCompletion.subsetSum n k hbound
  have hne : S.Nonempty := by
    by_contra! hempty
    rw [hempty, CycleCompletion.sumLabels, Finset.sum_empty] at hS
    omega
  refine ⟨S, hne, ?_, hS⟩
  rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, hx⟩⟩

private def CycleCompletion.missing (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset \ (SimpleGraph.cycleGraph n).edgeFinset

private def CycleCompletion.graph {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.cycleGraph n ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

private instance CycleCompletion.decGraph {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    DecidableRel (CycleCompletion.graph E).Adj := by
  unfold CycleCompletion.graph
  infer_instance

private theorem CycleCompletion.graph_edges {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ CycleCompletion.missing n) :
    (CycleCompletion.graph E).edgeSet = (SimpleGraph.cycleGraph n).edgeSet ∪
      (E : Set (Sym2 (Fin n))) := by
  unfold CycleCompletion.graph
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
  have hdiag : (E : Set (Sym2 (Fin n))) \ Sym2.diagSet = E := by
    ext e
    refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
    intro hd
    have he' := Finset.mem_sdiff.mp (hE he)
    exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset he'.1 hd
  rw [hdiag]

private theorem CycleCompletion.added_edges {n : ℕ} {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ CycleCompletion.missing n) :
    (CycleCompletion.graph E).edgeSet \ (SimpleGraph.cycleGraph n).edgeSet =
      (E : Set (Sym2 (Fin n))) := by
  rw [CycleCompletion.graph_edges hE]
  ext e
  have hn : e ∈ E → e ∉ (SimpleGraph.cycleGraph n).edgeSet :=
    fun he hc => (Finset.mem_sdiff.mp (hE he)).2 (SimpleGraph.mem_edgeFinset.mpr hc)
  simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
  tauto

private theorem CycleCompletion.represent {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : SimpleGraph.cycleGraph n ≤ G) :
    ∃ E : Finset (Sym2 (Fin n)), E ⊆ CycleCompletion.missing n ∧ CycleCompletion.graph E = G := by
  classical
  let E := (G.edgeSet \ (SimpleGraph.cycleGraph n).edgeSet).toFinset
  have hE : E ⊆ CycleCompletion.missing n := by
    intro e he
    change e ∈ (G.edgeSet \ (SimpleGraph.cycleGraph n).edgeSet).toFinset at he
    rw [Set.mem_toFinset] at he
    exact Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono le_top he.1), fun hc => he.2 (SimpleGraph.mem_edgeFinset.mp hc)⟩
  refine ⟨E, hE, SimpleGraph.edgeSet_inj.mp ?_⟩
  rw [CycleCompletion.graph_edges hE]
  simpa only [E, Set.coe_toFinset] using
    (Set.union_sdiff_cancel (SimpleGraph.edgeSet_mono hG))

private def CycleCompletion.costs (n : ℕ) : Finset ℕ :=
  ((CycleCompletion.missing n).powerset.filter
    (fun E => CycleCompletion.covers (CycleCompletion.graph E))).image Finset.card

private theorem CycleCompletion.costs_nonempty (n : ℕ) : (CycleCompletion.costs n).Nonempty := by
  obtain ⟨E, hE, htop⟩ := CycleCompletion.represent (⊤ : SimpleGraph (Fin n)) le_top
  refine ⟨E.card, Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hE, htop ▸ CycleCompletion.top_covers n⟩, rfl⟩⟩

private def CycleCompletion.minimum (n : ℕ) : ℕ :=
  (CycleCompletion.costs n).min' (CycleCompletion.costs_nonempty n)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨CycleCompletion.minimum, fun n _ => ?_⟩
  have covers_iff (G : SimpleGraph (Fin n)) :
      CycleCompletion.covers G ↔
        ∀ k : ℕ, 1 ≤ k → k ≤ n * (n + 1) / 2 →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            (G.induce (S : Set (Fin n))).Connected ∧ S.sum (fun v => v.val + 1) = k := by
    simp only [CycleCompletion.covers, CycleCompletion.total_eq, Finset.mem_Icc,
      and_imp, CycleCompletion.sumLabels]
  obtain ⟨E, hE, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (CycleCompletion.costs_nonempty n))
  obtain ⟨hsub, hcover⟩ := Finset.mem_filter.mp hE
  have hcost {A : Finset (Sym2 (Fin n))} (hA : A ⊆ CycleCompletion.missing n) :
      ((CycleCompletion.graph A).edgeSet \ (SimpleGraph.cycleGraph n).edgeSet).ncard = A.card := by
    rw [CycleCompletion.added_edges hA, Set.ncard_coe_finset]
  constructor
  · exact ⟨CycleCompletion.graph E, ⟨le_sup_left, (covers_iff _).mp hcover⟩,
      (hcost (Finset.mem_powerset.mp hsub)).trans hmin⟩
  · intro G hG
    obtain ⟨A, hA, rfl⟩ := CycleCompletion.represent G hG.1
    change CycleCompletion.minimum n ≤
      ((CycleCompletion.graph A).edgeSet \ (SimpleGraph.cycleGraph n).edgeSet).ncard
    rw [hcost hA]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hA, (covers_iff _).mpr hG.2⟩, rfl⟩)

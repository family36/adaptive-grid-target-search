import R0067.ArcsPos

/-!
# The snake trace as a simple lattice path

Insert one midpoint per step. The compressed trace consists exactly of
the first center, the midpoints crossing block boundaries in order, and
the final center. The lattice points used here do not contribute to the
vertex count of the compressed graph.
-/

namespace R0067.Compressed
open Plane Segment

noncomputable section

variable {n : ℕ} {u v : Cell n} {p : List (Cell n)} {q : Pt}

/-- List of all unit lattice points of the path, including both endpoints. -/
def tracePath (u : Cell n) (p : List (Cell n)) : List Pt :=
  center u :: (edges u p).flatMap (fun e => [mid e, center e.2])

theorem tracePath_cons (u v : Cell n) (p : List (Cell n)) :
    tracePath u (v :: p) = center u :: mid (u, v) :: tracePath v p := rfl

theorem mem_tracePath :
    q ∈ tracePath u p ↔ (∃ x ∈ u :: p, center x = q) ∨ ∃ e ∈ edges u p, mid e = q := by
  induction p generalizing u with
  | nil => simp [tracePath, edges, eq_comm]
  | cons v p ih =>
    rw [tracePath_cons, List.mem_cons, List.mem_cons, ih, edges]
    simp only [List.exists_mem_cons_iff, eq_comm]
    simp only [or_assoc, or_left_comm]

private theorem bisect_step (ha : Adj u v) :
    UnitStep (center u) (mid (u, v)) ∧ UnitStep (mid (u, v)) (center v) := by
  simp only [Adj, UnitStep, Nat.dist, center, mid] at *
  omega

theorem tracePath_chain (hc : (u :: p).IsChain Adj) : (tracePath u p).IsChain UnitStep := by
  induction p generalizing u with
  | nil => exact .singleton _
  | cons v p ih =>
    obtain ⟨ha, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨h₁, h₂⟩ := bisect_step ha
    rw [tracePath_cons]
    exact .cons_cons h₁ (.cons_cons h₂ (ih hc'))

theorem tracePath_nodup (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup) :
    (tracePath u p).Nodup := by
  induction p generalizing u with
  | nil => exact List.nodup_singleton _
  | cons v p ih =>
    obtain ⟨ha, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hu, hd'⟩ := List.nodup_cons.mp hd
    rw [tracePath_cons, List.nodup_cons, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ih hc' hd'⟩
    · rintro (heq | h)
      · exact center_ne_mid _ ha heq
      rcases mem_tracePath.mp h with ⟨x, hx, heq⟩ | ⟨e, he, heq⟩
      · exact hu ((center_injective n heq) ▸ hx)
      · exact center_ne_mid _ (edges_adj hc' he) heq.symm
    · intro h
      rcases mem_tracePath.mp h with ⟨x, hx, heq⟩ | ⟨e, he, heq⟩
      · exact center_ne_mid _ ha heq
      · have h₁ : e = (u, v) := mid_inj_edges hc hd (by rw [edges]; exact List.mem_cons_of_mem _ he)
          (by rw [edges]; exact List.mem_cons_self) heq
        subst e
        have hn := edges_nodup hd
        rw [edges] at hn
        exact (List.nodup_cons.mp hn).1 he

variable [Scale n]

def traceMarks (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n)) : List Pt :=
  (trace (m n) (crossings (block hn) u p)).map (pos hn u p)

theorem traceMarks_eq (hn : 2 ^ 40 ≤ n) :
    traceMarks hn u p = center u ::
      ((crossings (block hn) u p).map mid ++ [center ((u :: p).getLast (by simp))]) := by
  unfold traceMarks trace
  rw [List.map_cons, List.map_append, List.map_map]
  congr 2
  exact List.attach_map_val (l := crossings (block hn) u p) (f := mid)

omit [Scale n] in
private theorem mids_sublist (hp : p ≠ []) :
    (center u :: ((edges u p).map mid ++ [center ((u :: p).getLast (by simp))])).Sublist
      (tracePath u p) := by
  induction p generalizing u with
  | nil => exact (hp rfl).elim
  | cons v p ih =>
    rw [tracePath_cons, edges, List.map_cons, List.cons_append, List.cons_sublist_cons,
        List.cons_sublist_cons, List.getLast_cons_cons]
    by_cases he : p = []
    · subst p
      exact List.Sublist.refl _
    · exact List.sublist_of_cons_sublist (ih (u := v) he)

theorem traceMarks_sublist (hn : 2 ^ 40 ≤ n) (he : crossings (block hn) u p ≠ []) :
    (traceMarks hn u p).Sublist (tracePath u p) := by
  have hp : p ≠ [] := by
    rintro rfl
    exact he rfl
  rw [traceMarks_eq]
  apply List.Sublist.trans _ (mids_sublist hp)
  rw [List.cons_sublist_cons]
  exact (List.filter_sublist.map _).append_right _

theorem tracePath_filter (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj)
    (hd : (u :: p).Nodup) (he : crossings (block hn) u p ≠ []) :
    (tracePath u p).filter (fun q => decide (q ∈ traceMarks hn u p)) = traceMarks hn u p := by
  have hs := (traceMarks_sublist hn he).filter (fun q => decide (q ∈ traceMarks hn u p))
  rw [List.filter_eq_self.mpr (fun q h => decide_eq_true h)] at hs
  exact (hs.eq_of_length_le (((tracePath_nodup hc hd).filter _).length_le_of_subset
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2))).symm

/-- Every point of the expanded path on a block boundary has been kept. -/
theorem line_mem_traceMarks (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj)
    (hq : q ∈ tracePath u p) (hb : OnLine n q) : q ∈ traceMarks hn u p := by
  rcases mem_tracePath.mp hq with ⟨x, _, rfl⟩ | ⟨e, he, rfl⟩
  · exact (center_off_line _ x hb).elim
  · have hm := (mid_line_iff hn (edges_adj hc he)).mp hb
    rw [traceMarks_eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem (f := mid) (mem_crossings.mpr ⟨he, hm⟩)))

theorem vertex_mem_traceMarks (hn : 2 ^ 40 ≤ n) (hc : (u :: p).IsChain Adj)
    (v : Points hn u p) (hv : pos hn u p v ∈ tracePath u p) :
    pos hn u p v ∈ traceMarks hn u p := by
  rcases v with x | e | _ | _
  · exact line_mem_traceMarks hn hc hv (.inl ⟨x.1.val, rfl⟩)
  · rw [traceMarks_eq]
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem (f := mid) e.property))
  · rw [traceMarks_eq]
    exact List.mem_cons_self
  · rw [traceMarks_eq]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

end
end R0067.Compressed

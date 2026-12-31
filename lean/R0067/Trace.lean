import R0067.TracePath
import R0067.TraceSlices

/-!
# Drawing the trace arcs in the doubled grid

An arc is the infix of the full lattice path from one mark to the
next mark. Any unmarked point is strictly inside a coarse block and,
by simplicity of the full path, belongs to only one such arc.
-/

namespace R0067.Compressed
open Plane

private theorem interior_mem {α : Type} {φ : α → Pt} {x y : α} {q : Pt}
    {t : List Pt} (hq : q ∈ φ x :: (t ++ [φ y])) (hn : ∀ v, q ≠ φ v) : q ∈ t := by
  rcases List.mem_cons.mp hq with h | h
  · exact (hn x h).elim
  · exact (List.mem_append.mp h).resolve_right (fun h => hn y (List.mem_singleton.mp h))

theorem trace_drawing {n : ℕ} [Scale n] (hn : 2 ^ 40 ≤ n) {u : Cell n} {p : List (Cell n)}
    (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup)
    (he : crossings (block hn) u p ≠ []) :
    Drawing (pos hn u p) (tracePair hn u p) (fun q => ¬ OnLine n q) := by
  let φ := pos hn u p
  let f : Pt → Bool := fun q => decide (q ∈ traceMarks hn u p)
  let R := fun (a b : Points hn u p) (l : List Pt) =>
    ∃ t, l = φ a :: (t ++ [φ b]) ∧ l <:+: tracePath u p ∧
      f (φ a) ∧ f (φ b) ∧ ∀ q ∈ t, ¬ f q
  have hd' := tracePath_nodup hc hd
  have hinj : Function.Injective φ := pos_injective hn hc hd he
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hpair : [φ a, φ b] <:+: (tracePath u p).filter f := by
      rw [show (tracePath u p).filter f = traceMarks hn u p from tracePath_filter hn hc hd he]
      exact List.IsInfix.map φ hab
    obtain ⟨t, ht, hgap⟩ := trace_slice_exists hpair
    have hmarks := hpair.sublist.subset
    refine ⟨φ a :: (t ++ [φ b]), t, rfl, ht, ?_, ?_, hgap⟩
    · exact (List.mem_filter.mp (hmarks List.mem_cons_self)).2
    · exact (List.mem_filter.mp (hmarks (by simp))).2
  · rintro a b l ⟨t, rfl, ht, _, _, hgap⟩
    refine ⟨rfl, ?_, hd'.sublist ht.sublist, (tracePath_chain hc).infix ht, ?_⟩
    · rw [← List.cons_append, List.getLast?_append]
      rfl
    · intro v hv
      have hmv : f (φ v) := decide_eq_true (vertex_mem_traceMarks hn hc v (ht.sublist.subset hv))
      rcases List.mem_cons.mp hv with h | h
      · exact .inl (hinj h)
      · rcases List.mem_append.mp h with h | h
        · exact (hgap _ h hmv).elim
        · exact .inr (hinj (List.mem_singleton.mp h))
  · rintro a b l q ⟨t, rfl, ht, _, _, hgap⟩ hq hne hl
    have hm : f q := decide_eq_true (line_mem_traceMarks hn hc (ht.sublist.subset hq) hl)
    exact hgap q (interior_mem hq hne) hm
  · rintro a b l c d k q ⟨t, rfl, ht, ha, hb, hgap⟩
      ⟨t', rfl, ht', hc', hd'', hgap'⟩ hq hq' hne
    obtain ⟨hac, hbd⟩ := trace_slice_unique hd' ht ha hb hgap (interior_mem hq hne)
      ht' hc' hd'' hgap' (interior_mem hq' hne)
    exact ⟨hinj hac, hinj hbd⟩

end R0067.Compressed

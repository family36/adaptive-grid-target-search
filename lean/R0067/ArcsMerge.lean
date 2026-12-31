import R0067.ArcsPos

/-!
# Combining the two families of arcs

Each family has a preferred direction. At an interior point of an arc on a
coarse side, a head arc cannot pass through: its interior is off all coarse
lines. For each unordered pair of adjacent vertices, retain one candidate
and use its reverse for the opposite dart. This discards duplicate arcs
without altering the set of vertices or the adjacency relation.
-/

namespace R0067.Compressed

open Plane

variable {α : Type} {φ : α → Pt} {D E : α → α → Prop} {P : Pt → Prop}

theorem Arc.reverse {a b : α} {l : List Pt} (h : Arc φ a b l) : Arc φ b a l.reverse := by
  refine ⟨by rw [List.head?_reverse, h.last], by rw [List.getLast?_reverse, h.head],
    List.nodup_reverse.mpr h.nodup, List.isChain_reverse.mpr ?_, ?_⟩
  · refine h.chain.imp (fun a b hab => ?_)
    simp only [UnitStep, Nat.dist] at hab ⊢
    omega
  · exact fun v hv => (h.avoid v (List.mem_reverse.mp hv)).symm

theorem Drawing.join (s : Drawing φ D P) (t : Drawing φ E (fun q => ¬ P q)) :
    Drawing φ (fun a b => D a b ∨ E a b) (fun _ => True) := by
  obtain ⟨S, hs, hvs, hps, hds⟩ := s.exists_arcs
  obtain ⟨T, ht, hvt, hpt, hdt⟩ := t.exists_arcs
  refine ⟨fun a b l => S a b l ∨ T a b l, ?_, ?_, by intros; trivial, ?_⟩
  · rintro a b (h|h)
    · obtain ⟨l, hl⟩ := hs a b h
      exact ⟨l, .inl hl⟩
    · obtain ⟨l, hl⟩ := ht a b h
      exact ⟨l, .inr hl⟩
  · rintro a b l (h|h)
    · exact hvs a b l h
    · exact hvt a b l h
  · rintro a b l c d k q (hl|hl) (hk|hk) hq hq' hne
    · exact hds a b l c d k q hl hk hq hq' hne
    · exact (hpt c d k q hk hq' hne (hps a b l q hl hq hne)).elim
    · exact (hpt a b l q hl hq hne (hps c d k q hk hq' hne)).elim
    · exact hdt a b l c d k q hl hk hq hq' hne

private def before (x y : Pt) := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

private theorem before_flip {x y : Pt} (h : x ≠ y) : before y x ↔ ¬ before x y := by
  simp only [before, ne_eq, Prod.ext_iff] at *
  omega

variable {G : SimpleGraph α}

/-- Once a coherent family of forward arcs is available, the two dart
orientations can be coupled even when distinct drawings join the same pair. -/
theorem Drawing.toPaths (s : Drawing φ D P) (hi : Function.Injective φ)
    (hg : ∀ a b, G.Adj a b → D a b ∨ D b a) : Nonempty (Paths G) := by
  classical
  obtain ⟨R, hr, hv, _, hd⟩ := s.exists_arcs
  let can (d : G.Dart) (l : List Pt) := R d.fst d.snd l ∨ R d.snd d.fst l.reverse
  have hcan (d : G.Dart) : ∃ l, can d l := by
    rcases hg d.fst d.snd d.adj with h|h
    · obtain ⟨l, hl⟩ := hr _ _ h
      exact ⟨l, .inl hl⟩
    · obtain ⟨l, hl⟩ := hr _ _ h
      exact ⟨l.reverse, .inr (by rw [List.reverse_reverse]; exact hl)⟩
  choose F hF using hcan
  let orient (d : G.Dart) := before (φ d.fst) (φ d.snd)
  let L (d : G.Dart) := if orient d then F d else (F d.symm).reverse
  have hL (d : G.Dart) : can d (L d) := by
    unfold L
    split
    · exact hF d
    · rcases hF d.symm with h|h
      · exact .inr (by rw [List.reverse_reverse]; exact h)
      · exact .inl h
  have hrev (d : G.Dart) : L d.symm = (L d).reverse := by
    have h : orient d.symm ↔ ¬ orient d := before_flip (hi.ne d.fst_ne_snd)
    by_cases hor : orient d <;> simp [L, h, hor]
  have ha (d : G.Dart) : Arc φ d.fst d.snd (L d) := by
    rcases hL d with h|h
    · exact hv _ _ _ h
    · simpa only [List.reverse_reverse] using (hv _ _ _ h).reverse
  refine ⟨φ, hi, L, fun d => (ha d).head, hrev, fun d => (ha d).nodup,
    fun d => (ha d).chain, fun d => (ha d).avoid, ?_⟩
  intro d e q hq hk hne
  have hq' := List.mem_reverse.mpr hq
  have hk' := List.mem_reverse.mpr hk
  rcases hL d with hl|hl <;> rcases hL e with hm|hm
  · obtain ⟨h₁,h₂⟩ := hd _ _ _ _ _ _ q hl hm hq hk hne
    exact .inl (SimpleGraph.Dart.ext d e (Prod.ext h₁ h₂))
  · obtain ⟨h₁,h₂⟩ := hd _ _ _ _ _ _ q hl hm hq hk' hne
    exact .inr (SimpleGraph.Dart.ext d e.symm (Prod.ext h₁ h₂))
  · obtain ⟨h₁,h₂⟩ := hd _ _ _ _ _ _ q hl hm hq' hk hne
    exact .inr (SimpleGraph.Dart.ext d e.symm (Prod.ext h₂ h₁))
  · obtain ⟨h₁,h₂⟩ := hd _ _ _ _ _ _ q hl hm hq' hk' hne
    exact .inl (SimpleGraph.Dart.ext d e (Prod.ext h₂ h₁))

theorem paths_of_drawings {n : ℕ} [Scale n] (hn : 2 ^ 40 ≤ n) {u : Cell n} {p : List (Cell n)}
    (hc : (u :: p).IsChain Adj) (hd : (u :: p).Nodup) (he : crossings (block hn) u p ≠ [])
    (s : Drawing (pos hn u p) (sidePair hn u p) (OnLine n))
    (t : Drawing (pos hn u p) (tracePair hn u p) (fun q => ¬ OnLine n q)) :
    Nonempty (Paths (graph (coarse hn) (crossings (block hn) u p))) := by
  apply (s.join t).toPaths (pos_injective hn hc hd he)
  rintro a b ⟨_, l, rfl|⟨x, y, hxy, rfl⟩, hab|hba⟩
  · exact .inl (.inr hab)
  · exact .inr (.inr hba)
  · exact .inl (.inl ⟨x, y, hxy, hab⟩)
  · exact .inr (.inl ⟨x, y, hxy, hba⟩)

end R0067.Compressed

#print axioms R0067.Compressed.paths_of_drawings

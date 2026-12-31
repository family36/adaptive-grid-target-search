import CutParams

/-! Descriptions shared by the geometric reduction and the counting bound. -/

open R0067
namespace Cutoff

def switches {α : Type} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = y then 0 else 1) + switches (y :: xs)

def region {n R : ℕ} (f : Cell n → Fin R) (w : Fin R → Option (Fin 128)) (i : Fin 128) :=
  Finset.univ.filter fun x => w (f x) = none ∨ w (f x) = some i

/-- Keep every candidate admissible, including words not produced by the separator. -/
def safe {n R : ℕ} (f : Cell n → Fin R) (w : Fin R → Option (Fin 128)) (i : Fin 128) :=
  if 8 * (region f w i).card ≤ n ^ 2 then region f w i else ∅

def Describes {n R K : ℕ} (f : Cell n → Fin R) (xs : Fin K → Cell n) : Prop :=
  ∃ (w : Fin R → Option (Fin 128)) (t : Fin K → Fin 128),
    1024 * switches (List.ofFn w) ≤ K ∧ 1024 * switches (List.ofFn t) ≤ K ∧
    ∀ j, xs j ∈ safe f w (t j)

end Cutoff

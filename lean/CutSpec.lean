import CutParams
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# A process stopped during a sequence of uniform draws

The ambient sample space and the prescribed information at each draw are arbitrary.
Indices count completed targets, so the draw at index `k` is for target `k+1`.
The last successful prefix and the whole observed walk can have different lengths.
-/

open R0067 MeasureTheory
namespace Cutoff
noncomputable section
universe u

structure Process (Ω : Type u) (n K : ℕ) where
  /-- Information at the start, including any randomized choice of obstacle and start. -/
  I : MeasurableSpace Ω
  /-- All information just before drawing, including the choice to draw and of the set. -/
  pre : ℕ → MeasurableSpace Ω
  /-- Information carried by the private randomness disclosed through that point. -/
  disclosed : ℕ → MeasurableSpace Ω
  B : Ω → Finset (Cell n)
  start : Ω → Cell n
  σ : Ω → ℕ
  /-- The path through the k-th hit, with [] as a missing record when k > σ. -/
  P : ℕ → Ω → List (Cell n)
  /-- The path through the actual stopping point, including any interrupted movement. -/
  Q : Ω → List (Cell n)
  /-- The event of drawing, the selected set, and the observed target. -/
  R : ℕ → Set Ω
  F : ℕ → Ω → Finset (Cell n)
  a : ℕ → Ω → Option (Cell n)

variable {Ω : Type u} {n K : ℕ}

namespace Process
variable (p : Process Ω n K)

def freeAt (k : ℕ) (ω : Ω) : Finset (Cell n) :=
  Finset.univ \ (p.B ω ∪ (p.P k ω).toFinset)

/-- Reachability at draw time in the induced four-neighbour graph. -/
def CanReach (k : ℕ) (ω : Ω) (x : Cell n) : Prop :=
  ∃ c, (p.P k ω).getLast? = some c ∧
    Relation.ReflTransGen (fun v w =>
      v ∈ insert c (p.freeAt k ω) ∧ w ∈ insert c (p.freeAt k ω) ∧ Adj v w) c x

/-- Missing draws do not hit any region. -/
def drawIn (k : ℕ) (D : Finset (Cell n)) : Set Ω :=
  {ω | ∃ x ∈ D, p.a k ω = some x}

/-- Edge time is available only for a reached target, or at the start. -/
def time (ω : Ω) (k : ℕ) (_ : k ≤ p.σ ω) : ℕ :=
  (p.P k ω).length - 1

def lastTime (ω : Ω) : ℕ := p.time ω (p.σ ω) le_rfl

def short (δ : ℝ) : Set Ω :=
  {ω | p.σ ω = K ∧ (p.lastTime ω : ℝ) < limit n K δ}

/-- Rules for one complete observed record, including an optional final unfilled draw. -/
structure Record (ω : Ω) : Prop where
  size : 8 * (p.B ω).card ≤ n ^ 2
  count : p.σ ω ≤ K
  initial : p.P 0 ω = [p.start ω]
  missing : ∀ k, p.σ ω < k → p.P k ω = []
  simple : (p.Q ω).Nodup
  chain : (p.Q ω).IsChain Adj
  clear : ∀ v ∈ p.Q ω, v ∉ p.B ω
  prefixAtStop : (p.P (p.σ ω) ω).IsPrefix (p.Q ω)
  /-- A completed stage ends exactly at its unique draw's target. -/
  reached : ∀ k, k < p.σ ω → ω ∈ p.R k ∧
    ∃ x u, p.a k ω = some x ∧ p.P (k+1) ω = p.P k ω ++ (u ++ [x])
  /-- No draw after an unfinished stage or after completing K targets. -/
  drawn : ∀ k, ω ∈ p.R k → k < K ∧ k ≤ p.σ ω ∧
    p.F k ω ⊆ p.freeAt k ω ∧ n ^ 2 ≤ 4 * (p.F k ω).card ∧
    ∃ x ∈ p.F k ω, p.a k ω = some x
  absent : ∀ k, ω ∉ p.R k → p.F k ω = ∅ ∧ p.a k ω = none
  /-- An inaccessible target stops the process before any further movement. -/
  blocked : ∀ k x, p.a k ω = some x → ¬p.CanReach k ω x →
    p.σ ω = k ∧ p.Q ω = p.P k ω
  /-- A hit at the instant of a cutoff must be counted. -/
  pending : ∀ x, p.a (p.σ ω) ω = some x → x ∉ p.Q ω
  stoppedBefore : p.σ ω < K → ω ∉ p.R (p.σ ω) → p.Q ω = p.P (p.σ ω) ω
  finished : p.σ ω = K → p.Q ω = p.P K ω

/-- Only M forbids stopping early for any reason other than an inaccessible draw. -/
def IsM : Prop :=
  ∀ ω, p.σ ω < K → ω ∈ p.R (p.σ ω) ∧
    ∃ x, p.a (p.σ ω) ω = some x ∧ ¬p.CanReach (p.σ ω) ω x

end Process

/-- All questions about the discrete record `f` can be answered on `R` using `m`. -/
def KnownOn {α : Type*} (m : MeasurableSpace Ω) (R : Set Ω) (f : Ω → α) : Prop :=
  ∀ s : Set α, MeasurableSet[m] (R ∩ (f ⁻¹' s))

/-- Natural inputs. The conditional distribution is imposed on the actual draw event
for every region D, before any post-draw decision. No future draw is required. -/
structure Valid [m : MeasurableSpace Ω] (μ : Measure Ω) (p : Process Ω n K) : Prop where
  record : ∀ ω, p.Record ω
  initial_le : ∀ k, p.I ≤ p.pre k
  pre_le : ∀ k, p.pre k ≤ m
  increasing : Monotone p.pre
  randomness : ∀ k, p.disclosed k ≤ p.pre k
  obstacle : Measurable[p.I, ⊤] p.B
  start : Measurable[p.I, ⊤] p.start
  count : Measurable[m, ⊤] p.σ
  prefixes : ∀ k, Measurable[m, ⊤] (p.P k)
  walk : Measurable[m, ⊤] p.Q
  draws : ∀ k, Measurable[m, ⊤] (p.a k)
  willDraw : ∀ k, MeasurableSet[p.pre k] (p.R k)
  choice : ∀ k, Measurable[p.pre k, ⊤] (p.F k)
  history : ∀ k i, i ≤ k → KnownOn (p.pre k) (p.R k) (p.P i)
  past : ∀ k i, i < k → KnownOn (p.pre k) (p.R k) (p.a i)
  uniform : ∀ k, k < K → ∀ (H : Set Ω), MeasurableSet[p.pre k] H → H ⊆ p.R k →
    ∀ D : Finset (Cell n), μ.real (H ∩ p.drawIn k D) =
      ∫ ω in H, (((p.F k ω ∩ D).card : ℝ) / (p.F k ω).card) ∂μ

/-- The indicator of joint completion and strict shortness, conditioned only on I. -/
def CutoffClaim : Prop :=
  ∀ (n K : ℕ) (δ : ℝ), Params n K δ →
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Process Ω n K), Valid μ p →
    (∀ᵐ ω ∂μ, μ[(p.short δ).indicator (fun _ => (1 : ℝ)) | p.I] ω ≤ bound K) ∧
      bound K ≤ 1 / 2

def MClaim : Prop :=
  ∀ (n K : ℕ) (δ : ℝ), Params n K δ →
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Process Ω n K), Valid μ p → p.IsM →
    1 / 4 ≤ μ.real {ω | p.σ ω < K} ∨
    1 / 4 ≤ μ.real {ω | limit n K δ ≤ (p.lastTime ω : ℝ)}

end
end Cutoff

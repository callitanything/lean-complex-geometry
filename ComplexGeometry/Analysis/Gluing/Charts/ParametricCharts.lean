module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity.Finset

/-!
# Holomorphic gluing equations depending on one parameter

Each compact set lies in a chart of the fiber. The transition from
chart i to chart j is defined only where the second coordinate lies
in the interior of the jth compact set. Points on a boundary therefore
have a comparison with points at which normal convergence is available.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

/-- Coordinates and frame changes for a family of linear gluing
equations. No cocycle identities are required for the estimates. -/
structure ParametricCharts (ι F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  K : ι → Set F
  compact : ∀ i, IsCompact (K i)
  overlap : ι → ι → Set (F × ℂ)
  isOpen_overlap : ∀ i j, IsOpen (overlap i j)
  coord : ι → ι → F × ℂ → F
  factor : ι → ι → F × ℂ → ℂ
  mem_interior : ∀ i j p, p ∈ overlap i j → coord i j p ∈ interior (K j)
  analytic_coord : ∀ i j, AnalyticOnNhd ℂ (coord i j) (overlap i j)
  analytic_factor : ∀ i j, AnalyticOnNhd ℂ (factor i j) (overlap i j)

namespace ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (P : ParametricCharts ι F)

/-- Every point of every compact set can be read in an interior. -/
def Covers (t : ℂ) : Prop :=
  ∀ i, ∀ x ∈ P.K i, ∃ j, (x, t) ∈ P.overlap i j

/-- The difference between the two readings at a point of an overlap. -/
def error (t : ℂ) (f : ι → F → ℂ) (i j : ι) (x : F) : ℂ :=
  f i x - P.factor i j (x, t) * f j (P.coord i j (x, t))

/-- A holomorphic section represented on neighborhoods of the compact sets. -/
def SectionAt (t : ℂ) (f : ι → F → ℂ) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (f i) (P.K i)) ∧
  ∀ i j, ∀ x ∈ P.K i, (x, t) ∈ P.overlap i j → P.error t f i j x = 0

/-- A solution of the possibly inhomogeneous equations on the interiors.
Only interior regularity is preserved in the compactness argument. -/
def Solves (t : ℂ) (d : ι → ι → F → ℂ) (g : ι → F → ℂ) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (g i) (interior (P.K i))) ∧
  ∀ i j, ∀ x ∈ interior (P.K i), (x, t) ∈ P.overlap i j → P.error t g i j x = d i j x

/-- Evaluation in chart k at a separates the solutions of the homogeneous equations. -/
def Separates (t : ℂ) (k : ι) (a : F) : Prop :=
  ∀ g, P.Solves t 0 g → g k a = 0 → ∀ i, ∀ x ∈ interior (P.K i), g i x = 0

/-- The equations converge at moving points of each compact set. -/
def Approximates (l : Ultrafilter ℂ) (t : ℂ) (f : ℂ → ι → F → ℂ)
    (d : ι → ι → F → ℂ) : Prop :=
  (∀ᶠ s in (l : Filter ℂ), ∀ i, AnalyticOnNhd ℂ (f s i) (P.K i)) ∧
  ∀ i j, ∀ x ∈ P.K i, (x, t) ∈ P.overlap i j →
    ∀ y : ℂ → F, Tendsto y l (𝓝 x) → (∀ᶠ s in (l : Filter ℂ), y s ∈ P.K i) →
      Tendsto (fun s ↦ P.error s (f s) i j (y s)) l (𝓝 (d i j x))

variable {P} {t : ℂ} {f g : ι → F → ℂ} {d : ι → ι → F → ℂ}

theorem SectionAt.mul (hf : P.SectionAt t f) (c : ℂ) :
    P.SectionAt t (fun i x ↦ c * f i x) := by
  refine ⟨fun i x hx ↦ analyticAt_const.mul (hf.1 i x hx), ?_⟩
  intro i j x hx h
  have he := hf.2 i j x hx h
  unfold error at he ⊢
  dsimp only
  rw [sub_eq_zero.mp he]
  ring

theorem Solves.sub (hf : P.Solves t d f) (hg : P.Solves t d g) :
    P.Solves t 0 (fun i x ↦ f i x - g i x) := by
  refine ⟨fun i x hx ↦ (hf.1 i x hx).sub (hg.1 i x hx), ?_⟩
  intro i j x hx h
  have he := (hf.2 i j x hx h).trans (hg.2 i j x hx h).symm
  change _ = (0 : ℂ)
  unfold error at he ⊢
  linear_combination he

theorem Separates.eq_of_solves {k : ι} {a : F} (h : P.Separates t k a)
    (hf : P.Solves t d f) (hg : P.Solves t d g) (ha : f k a = g k a) :
    ∀ i, ∀ x ∈ interior (P.K i), f i x = g i x :=
  fun i x hx ↦ sub_eq_zero.mp (h _ (hf.sub hg) (sub_eq_zero.mpr ha) i x hx)

end ParametricCharts
end ComplexGeometry

module

import ComplexGeometry.Surface.Fibration.Period.EulerNumber
import ComplexGeometry.Torus.EllipticCurve.Multiplication
import ComplexGeometry.Curve.Uniformization.GenusOneUniformization
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMotion
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.EllipticCurve.Nontrivial
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PicardGroup

/-!
# A common multiple of the return times on a genus one base
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

open scoped Manifold ContDiff ENat TauCeti.ComplexManifold
open Module TauCeti TopologicalSpace

attribute [local instance] nontrivial_ellipticQuotient

variable {E X B F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [TopologicalSpace F] [ConnectedSpace F] {p : X → B}
  {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]

/-- A single positive multiple of all periods gives one simultaneous
base change. The action on a nonzero rational class is then trivial. -/
theorem IsSurfaceOfGeneralType.eulerChar_pos_of_finite_periods
    (h : IsSurfaceOfGeneralType E X) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
    (hc : ∀ b, IsPreconnected (p ⁻¹' {b}))
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (e : EllipticQuotient L ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B)
    (T : FiberMotion p (e ∘ translationProjection L) F)
    (hr : T.HasFinitePeriods)
    (hn : Nontrivial (RationalCohomology ↥(p ⁻¹' {e (translationProjection L 0)}) 1)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  obtain ⟨n,hp',hr⟩ := hr
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  let q := fun x : EllipticQuotient L ↦ e (n • x)
  have hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q := fun y ↦
    (isLocalDiffeomorph_elliptic_nsmul L hp' y).comp _ _ (e.isLocalDiffeomorph _)
  have hg : 0 < curveGenus (EllipticQuotient L) :=
    (isComplexTorus_iff_curveGenus_eq_one.mp (isComplexTorus_translationQuotient L)).symm ▸
      Nat.zero_lt_one
  apply FiberSquare.positive_after_base_change (g := fun z ↦ (n : ℂ) * z)
    h hp hs hc hd hq hg T (isCoveringMap_translationProjection L)
    Quotient.mk_surjective (continuous_const.mul continuous_id) (mul_zero _) _ _ hn
  · intro z
    exact congrArg e ((nsmul_translationProjection L n z).trans
      (congrArg (translationProjection L) (nsmul_eq_mul n z)))
  · exact fun z hz ↦ hr z (congrArg e hz)

end ComplexGeometry

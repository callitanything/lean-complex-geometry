module

public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
public import ComplexGeometry.Surface.Blowup.CoordinateComparison
public import ComplexGeometry.Surface.Exceptional.RationalIntersection
import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Curve.Sphere.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Blow-up of a complex surface at a point

The construction chooses a model identification internally. Its projection and exceptional
fiber require no chosen coordinates from the user.
-/

public noncomputable section

open Function Set Module
open scoped ContDiff Manifold

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

private noncomputable def blowupModel (d : finrank ℂ E = 2) : E ≃L[ℂ] ℂ × ℂ := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  exact ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod, d])

/-- The blow-up at a point of a complex surface, using an internally chosen model. -/
@[expose] noncomputable def BlowupAt (d : finrank ℂ E = 2) (a : X) : Type _ :=
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  PointBlowup (show E ≃L[ℂ] ℂ × ℂ from
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod, d])) a

namespace BlowupAt

variable (d : finrank ℂ E = 2) (a : X)

instance : TopologicalSpace (BlowupAt d a) := by
  unfold BlowupAt
  infer_instance

instance : ChartedSpace E (BlowupAt d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  unfold BlowupAt
  infer_instance

instance [T2Space X] : T2Space (BlowupAt d a) :=
  by unfold BlowupAt; infer_instance

instance [ConnectedSpace X] : ConnectedSpace (BlowupAt d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  unfold BlowupAt
  infer_instance

instance [CompactSpace X] : CompactSpace (BlowupAt d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  unfold BlowupAt
  infer_instance

instance [IsManifold 𝓘(ℂ,E) ∞ X] : IsManifold 𝓘(ℂ,E) ∞ (BlowupAt d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  unfold BlowupAt
  infer_instance

/-- The projection from the point blow-up to the original space. -/
noncomputable def blowdown : BlowupAt d a → X := PointBlowup.blowdown (blowupModel d) a

/-- A parametrization of the exceptional fiber by the Riemann sphere. -/
noncomputable def exceptional : RiemannSphere → BlowupAt d a :=
  PointBlowup.exceptional (blowupModel d) a

/-- The blowdown map is surjective. -/
theorem surjective_blowdown : Surjective (blowdown d a) :=
  PointBlowup.surjective_blowdown (blowupModel d) a

/-- The exceptional curve is precisely the fiber over the center. -/
theorem range_exceptional : range (exceptional d a) = blowdown d a ⁻¹' {a} :=
  PointBlowup.range_exceptional (blowupModel d) a

/-- Blowdown is proper, including for a noncompact original space. -/
theorem isProperMap_blowdown : IsProperMap (blowdown d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact PointBlowup.isProperMap_blowdown (blowupModel d) a

/-- Blowdown is holomorphic. -/
theorem contMDiff_blowdown [IsManifold 𝓘(ℂ,E) ∞ X] :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (blowdown d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact PointBlowup.contMDiff_blowdown (blowupModel d) a

/-- The exceptional parametrization is injective. -/
theorem injective_exceptional : Injective (exceptional d a) :=
  PointBlowup.injective_exceptional (blowupModel d) a

/-- The exceptional parametrization is holomorphic. -/
theorem contMDiff_exceptional [IsManifold 𝓘(ℂ,E) ∞ X] :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (exceptional d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact PointBlowup.contMDiff_exceptional (blowupModel d) a

/-- Off the center, blowdown is a biholomorphism onto the complement. -/
noncomputable def awayDiffeomorph [IsManifold 𝓘(ℂ,E) ∞ X] :
    PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) (BlowupAt d a) X ∞ := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact PointBlowup.awayDiffeomorph (blowupModel d) a

/-- The source of the biholomorphism is the complement of the exceptional fiber. -/
theorem awayDiffeomorph_source [IsManifold 𝓘(ℂ,E) ∞ X] :
    (awayDiffeomorph d a).source = blowdown d a ⁻¹' {a}ᶜ := by
  unfold awayDiffeomorph blowdown
  rfl

/-- The target of the biholomorphism is the complement of the center. -/
theorem awayDiffeomorph_target [IsManifold 𝓘(ℂ,E) ∞ X] :
    (awayDiffeomorph d a).target = {a}ᶜ := by
  unfold awayDiffeomorph
  rfl

/-- The forward map of the biholomorphism is blowdown. -/
theorem awayDiffeomorph_apply [IsManifold 𝓘(ℂ,E) ∞ X]
    (x : BlowupAt d a) : awayDiffeomorph d a x = blowdown d a x := by
  unfold awayDiffeomorph blowdown
  rfl

/-- The exceptional fiber of a complex surface is an embedded rational curve. -/
theorem isEmbeddedRationalCurve [IsManifold 𝓘(ℂ,E) ∞ X] :
    IsEmbeddedRationalCurve E (exceptional d a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact PointBlowup.isEmbeddedRationalCurve (blowupModel d) a

/-- On a Hausdorff complex surface, the exceptional curve has self-intersection minus one. -/
theorem selfIntersection [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] :
    (isEmbeddedRationalCurve d a).selfIntersection d = -1 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  exact PointBlowup.selfIntersection (blowupModel d) a

/-- Blowdown is a point blow-down. -/
theorem isPointBlowdown : IsPointBlowdown E (blowdown d a) :=
  PointBlowup.isPointBlowdown (blowupModel d) a

/-- The unique biholomorphism over a complex surface from the point blow-up
to the blow-up defined using a specified model identification. -/
noncomputable def coordinateEquiv [IsManifold 𝓘(ℂ,E) ∞ X]
    (e : E ≃L[ℂ] ℂ × ℂ) :
    BlowupAt d a ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e a :=
  PointBlowup.coordinateEquiv (blowupModel d) e a

/-- The coordinate comparison commutes with blowdown. -/
theorem coordinateEquiv_blowdown [IsManifold 𝓘(ℂ,E) ∞ X]
    (e : E ≃L[ℂ] ℂ × ℂ) (p : BlowupAt d a) :
    PointBlowup.blowdown e a (coordinateEquiv d a e p) = blowdown d a p :=
  PointBlowup.coordinateEquiv_blowdown (blowupModel d) e a p

/-- A biholomorphism over the original surface is the coordinate comparison. -/
theorem coordinateEquiv_unique [IsManifold 𝓘(ℂ,E) ∞ X]
    (e : E ≃L[ℂ] ℂ × ℂ)
    (φ : BlowupAt d a ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e a)
    (hφ : ∀ p, PointBlowup.blowdown e a (φ p) = blowdown d a p) :
    φ = coordinateEquiv d a e :=
  PointBlowup.coordinateEquiv_unique (blowupModel d) e a φ hφ

/-- The coordinate comparison maps the exceptional fiber onto the exceptional fiber. -/
theorem coordinateEquiv_exceptional [IsManifold 𝓘(ℂ,E) ∞ X]
    (e : E ≃L[ℂ] ℂ × ℂ) :
    coordinateEquiv d a e '' range (exceptional d a) = range (PointBlowup.exceptional e a) :=
  PointBlowup.coordinateEquiv_exceptional (blowupModel d) e a

end BlowupAt

/-- A point blow-down has a two-dimensional complex model. -/
theorem IsPointBlowdown.finrank_eq_two {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    {p : Y → X} (hp : IsPointBlowdown E p) : finrank ℂ E = 2 := by
  obtain ⟨e, _, _, _⟩ := hp
  exact PointBlowup.finrank_eq_two e

/-- For a two-dimensional complex model and a manifold target, a map is a point blow-down
exactly when it is identified over the target with blowdown from a blow-up at a point. -/
theorem isPointBlowdown_iff_exists_blowupAt {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ X]
    (p : Y → X) (d : finrank ℂ E = 2) :
    IsPointBlowdown E p ↔ ∃ (a : X) (φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ BlowupAt d a),
      ∀ y, BlowupAt.blowdown d a (φ y) = p y := by
  constructor
  · rintro ⟨e,a,φ,hφ⟩
    let ψ := BlowupAt.coordinateEquiv d a e
    refine ⟨a, φ.trans ψ.symm, fun y ↦ ?_⟩
    have h := BlowupAt.coordinateEquiv_blowdown d a e (ψ.symm (φ y))
    change PointBlowup.blowdown e a (ψ (ψ.symm (φ y))) =
      BlowupAt.blowdown d a (ψ.symm (φ y)) at h
    rw [ψ.apply_symm_apply] at h
    exact h.symm.trans (hφ y)
  · rintro ⟨a,φ,hφ⟩
    let ψ := BlowupAt.coordinateEquiv d a (blowupModel d)
    refine ⟨blowupModel d,a,φ.trans ψ,fun y ↦ ?_⟩
    exact (BlowupAt.coordinateEquiv_blowdown d a _ (φ y)).trans (hφ y)

end ComplexGeometry

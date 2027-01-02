module

import ComplexGeometry.Surface.Elliptic.Discriminant.PowerLiftDiscriminant
import ComplexGeometry.Surface.Elliptic.Equality.SmoothSupportPrimitive
import ComplexGeometry.LineBundle.Root.Cover.ProperRootTube
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
import ComplexGeometry.Curve.Chart.CurveParameterChart
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameterFibers
import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeSubmersion
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# Nonvanishing on a coordinate tube with smooth central support
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)
  {i b : B} {U : Opens B}

theorem discriminant_ne_zero_of_root_tube
    (hb : b ∈ U) (hU : IsConnected (U : Set B)) (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
    (hi : U ≤ D.R.domain i) (hd : ∀ z ∈ U, z ≠ b →
      ∀ x, p x = z → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hr : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b})
    (A : RootPresentation E (fun x : fiberTube f.holomorphic.continuous U ↦
      curveParameter b (p x.val))) (hA : A.IsReduced) :
    D.discriminant.val b ≠ 0 := by
  let M := fiberTube f.holomorphic.continuous U
  let q : A.Cover → X := Subtype.val ∘ A.projection
  have hq : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q := fun r ↦
    (A.isLocalDiffeomorph_projection r).comp _ _
      (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) M _)
  have hUq (r : A.Cover) : p (q r) ∈ U := (A.projection r).property
  obtain ⟨ho,hpr,hc⟩ := A.parameter_fibers_tube f.holomorphic f.proper f.connected hb hU hu
  have hda := A.surjective_parameter_tube f.holomorphic hu hA hr
    (fun x hx hn ↦ hd _ hx hn x rfl)
  have hn (r : A.Cover) :
      verticalField f.holomorphic f.surjective D.R D.U D.correction D.e i (q r) ≠ 0 := by
    by_cases hz : p (q r) = b
    · rw [verticalField_ne_zero_iff _ _ _ _ _ _ (hi (hUq r)), hz]
      have hs := isDefiningSection_primitiveFiber_of_regularLocus f.holomorphic f.surjective
        b (f.connected b) hr D.e
      exact hs.transverse _ ((hs.zero_iff _).mpr hz)
    exact verticalField_ne_zero_of_regular _ _ _ _ _ _ (hi (hUq r)) (hd _ (hUq r) hz)
  obtain ⟨x,hx⟩ := f.surjective b
  obtain ⟨y,hy⟩ := A.surjective_projection ⟨x,show p x ∈ U from hx.symm ▸ hb⟩
  have he : p (q y) = b := (congrArg (fun z : M ↦ p z.val) hy).trans hx
  refine he ▸ D.discriminant_ne_zero_of_power_lift A.contMDiff_parameter ho hpr hda hc hq
    (fun r ↦ hi (hUq r)) hn A.positive (t := curveParameter b)
    (fun r ↦ (isLocalDiffeomorphAt_curveParameter (hu (hUq r))).contMDiffAt)
    (funext A.parameter_pow) ?_ y
  intro r h
  have hz := mt (A.parameter_eq_zero_iff_tube f.holomorphic hu r).mpr h
  exact ⟨⟨hi (hUq r),(mem_regularValueOpen _ _ _ _).mpr (hd _ (hUq r) hz)⟩,
    fun _ ha _ hb' he' ↦ A.injOn_projection_fiber h ha hb' (Subtype.ext he')⟩

end ComplexGeometry.IsEllipticFibration.PeriodData

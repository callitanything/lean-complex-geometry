module

import ComplexGeometry.Fibration.VerticalDivisor.VerticalComparison
import ComplexGeometry.Fibration.Tube.Section.TubeMap
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder
import ComplexGeometry.Divisor.Residual.ResidualGeneration
import ComplexGeometry.Fibration.Curve.CurveDescent
import ComplexGeometry.LineBundle.Frame.FrameComparison

/-!
# The comparison for a vertical section is bijective over every tube

On a smaller tube the comparison sends a frame to the residual
generator. The result over an arbitrary open follows by gluing.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {D : Function.locallyFinsupp B ℤ} (hD : 0 ≤ D)
  (h : ∀ b, HasVerticalOrderAt hp u b (D b).toNat)
  {a : ((CurveDivisor.line D).pullback hp).Hom L}
  (he : a.mapSections ((CurveDivisor.line D).pullbackSections hp (CurveDivisor.canonicalSection D hD)) = u)

include ho hs hpr hconn

omit [T1Space B] in
theorem bijective_smul_residual_on_tube {U : Opens B} {b : U} {t : HolomorphicFunction ℂ U}
    {w : L.sectionsOn (fiberTube hp.continuous U)} (ht : IsSingleParameter t b)
    (hw : IsResidual (holomorphicPullback (contMDiff_tubeProjection hp U) t) w) :
    Bijective (fun g : HolomorphicFunction E (fiberTube hp.continuous U) ↦ g • w) := by
  have hd := dense_parameter_on_tube hp ho ht
  have hb := bijective_holomorphicPullback_tube hp ho hs hpr hconn U
  have hgen := bijective_smul_pullback_of_residual (contMDiff_tubeProjection hp U) hb ht hd hw
  refine ⟨smul_left_injective_of_dense (hw.dense hd), ?_⟩
  intro v
  obtain ⟨g, hg⟩ := hgen.surjective v
  exact ⟨holomorphicPullback (contMDiff_tubeProjection hp U) g, hg⟩

include h he in
theorem bijective_mapOn_of_vertical_order (W : Opens B) :
    Bijective (a.mapOn (fiberTube hp.continuous W)) := by
  apply a.bijective_mapOn_tube_of_basis hp.continuous
  intro W b hb
  obtain ⟨U, hbU, hUW, t, ht, s, w, hsf, hsec, hw, hres⟩ :=
    exists_vertical_comparison_on hD h ho hb
  refine ⟨U, hbU, hUW, ?_⟩
  let aU := a.pullback (contMDiff_subtypeVal (U := fiberTube hp.continuous U))
  have hmap : aU.mapSections ((CurveDivisor.line D).pullback hp |>.toOpen (fiberTube hp.continuous U)
      ((CurveDivisor.line D).pullbackSections hp (CurveDivisor.canonicalSection D hD))) =
      L.toOpen (fiberTube hp.continuous U) u := by
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val he) x.val
    exact hh
  rw [hsec, hw] at hmap
  have hd : Dense {x | holomorphicPullback (contMDiff_tubeProjection hp U) t x ≠ 0} :=
    dense_parameter_on_tube hp ho ht
  have hdp : Dense {x | (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ (D b).toNat) x ≠ 0} := by
    apply hd.mono
    intro x hx
    exact pow_ne_zero _ hx
  have ha : aU.mapSections s = w := aU.mapSections_eq_of_smul hdp hmap
  exact aU.bijective_mapSections_of_frame hsf ha
    (bijective_smul_residual_on_tube hp ho hs hpr hconn ht hres)

end ComplexGeometry.LineCocycle

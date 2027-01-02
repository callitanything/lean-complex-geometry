module

import ComplexGeometry.Divisor.Arc.OpenTransverseArcs
import ComplexGeometry.Fibration.Parameter.FiberParameterIso
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Section.ScalarSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Divisor.Factorization.OpenPresentation
import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# Common equations for the base parameter and a section on a tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

open CurveDivisor

variable {U : Opens B} {t : HolomorphicFunction ℂ U}

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

omit [T1Space B] in
theorem presents_parameter (hU : U ≤ CurveDivisor.domain (point b) b)
    (ht : ∀ z : U, t z = curveParameter b z.val) :
    Presents (fun j ↦ (D.equations.line j).restrict (fiberTube hp.continuous U))
      (fun j ↦ (D.equations.line j).toOpen (fiberTube hp.continuous U) (D.equations.sectionAt j))
      D.weight (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) := by
  obtain ⟨e,he⟩ := exists_fiberParameterIso hp b hU ht
  have hh := (D.presents.toOpen (fiberTube hp.continuous U)).map_iso e.symm
  rw [← he] at hh
  rw [show e.symm.sectionsEquiv (e.sectionsEquiv _) = _ from e.sectionsEquiv.symm_apply_apply
    (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t))] at hh
  exact hh

omit [T1Space B] in
theorem exists_primitiveParameterIso (hU : U ≤ CurveDivisor.domain (point b) b)
    (ht : ∀ z : U, t z = curveParameter b z.val) :
    ∃ e : (LineCocycle.trivial E (fiberTube hp.continuous U)).Iso
        ((D.primitiveLine.restrict (fiberTube hp.continuous U)).power D.multiplicity),
      e.sectionsEquiv (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)) =
        (D.primitiveLine.restrict (fiberTube hp.continuous U)).powSection
          (D.primitiveLine.toOpen (fiberTube hp.continuous U) D.primitiveSection)
          D.multiplicity := by
  obtain ⟨e,he⟩ := exists_fiberParameterIso hp b hU ht
  obtain ⟨q,hq⟩ := D.exists_iso_primitive_pow
  let W := fiberTube hp.continuous U
  let r := q.pullback (contMDiff_subtypeVal (U := W))
  refine ⟨e.trans r,Subtype.ext (funext fun x ↦ ?_)⟩
  have he' := congrFun (congrArg Subtype.val he) x
  have hq' := congrFun (congrArg Subtype.val hq) x.val
  simp only [Iso.sectionsEquiv_apply,toOpen_apply,powSection_apply] at he' hq'
  change q.hom.val x.val * e.hom.val x *
    (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)).val x =
    D.primitiveSection.val x.val ^ D.multiplicity
  rw [mul_assoc,he',hq']

omit [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
omit [T1Space B] in
theorem tube_hasTransverseArcs (hb : b ∈ U) :
    HasTransverseArcs (fun j ↦ (D.equations.line j).restrict (fiberTube hp.continuous U))
      (fun j ↦ (D.equations.line j).toOpen (fiberTube hp.continuous U) (D.equations.sectionAt j)) := by
  apply D.hasTransverseArcs.toOpen
  intro j x hx
  have he := (fiberDivisorSection_zero_iff hp b x).mp
    (component_zero j (((D.equations.reduced j).eq_zero_iff x).mp hx))
  exact (show p x ∈ U from he.symm ▸ hb)

end LineCocycle.IsCompactDivisor

end ComplexGeometry

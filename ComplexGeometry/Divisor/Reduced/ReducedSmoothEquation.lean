module

public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface

/-!
# Transversality of a reduced equation on the smooth locus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}

theorem IsReducedEquationAt.surjective_of_slice {x : X} {f : X → ℂ}
    (hf : IsReducedEquationAt E S f x) (hx : x ∈ S)
    (h : IsHolomorphicSliceAt ℂ ℂ E S x) :
    Surjective (modelDifferential E ℂ f x) := by
  obtain ⟨U,g,hU,hg⟩ := h.exists_regular_equation
  have hz := hf.support.self_of_nhds.mp hx
  have hr := hg x hU
  obtain ⟨a,ha,he⟩ := hf.divides g hr.regular
    (hr.eq_zero.mono fun _ hy ↦ hy.mpr)
  have hu := (hf.regular.mdifferentiableAt (by simp)).hasMFDerivAt
  have hv := (ha.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := ((hu.mul hv).congr_of_eventuallyEq_abuse he).mfderiv
  intro c
  obtain ⟨v,hv⟩ := hr.surjective (hr.eq_zero.self_of_nhds.mpr hx) c
  have hdv : modelDifferential E ℂ g x v =
      f x * modelDifferential E ℂ a x v + a x * modelDifferential E ℂ f x v :=
    congrArg (fun u : TangentSpace 𝓘(ℂ,E) x →L[ℂ] ℂ ↦ u v) hd
  rw [hz,zero_mul,zero_add] at hdv
  refine ⟨a x • (show E from v),?_⟩
  rw [map_smul,smul_eq_mul,← hdv]
  exact hv

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

theorem IsReducedSection.surjective_of_slice (hr : L.IsReducedSection s S)
    {x : X} (hx : x ∈ S) (h : IsHolomorphicSliceAt ℂ ℂ E S x) :
    Surjective (sectionDifferential s x) :=
  (hr _ x (L.mem_domain x)).surjective_of_slice hx h

end LineCocycle

end ComplexGeometry

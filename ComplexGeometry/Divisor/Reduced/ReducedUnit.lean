module

public import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.LineBundle.Morphism.Basic

/-!
# A reduced equation multiplied by a unit
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}

theorem IsReducedEquationAt.of_unit_mul {x : X} {f g u : X → ℂ}
    (hf : IsReducedEquationAt E S f x)
    (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x) (hn : u x ≠ 0)
    (he : g =ᶠ[𝓝 x] u * f) : IsReducedEquationAt E S g x := by
  have hne := hu.continuousAt.eventually_ne hn
  refine ⟨(hu.mul hf.regular).congr_of_eventuallyEq he,?_,?_,?_⟩
  · exact (hf.nonzero.and_eventually (hne.and he)).mono fun y hy ↦
      hy.2.2.symm ▸ (show (u * f) y ≠ 0 from mul_ne_zero hy.2.1 hy.1)
  · filter_upwards [hf.support,hne,he] with y hy hny hey
    simp [hey,hny,hy]
  · intro a ha h
    obtain ⟨b,hb,hb'⟩ := hf.divides a ha h
    refine ⟨fun y ↦ b y / u y,hb.div₀ hu hn,?_⟩
    filter_upwards [he,hb',hne] with y hey hby hny
    simp only [hey,hby,Pi.mul_apply]
    field_simp

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {a : L.Hom K}

theorem IsReducedSection.of_mapSections (hr : L.IsReducedSection s S)
    (he : a.mapSections s = t) (hn : ∀ x, a.val x ≠ 0) :
    K.IsReducedSection t S := by
  intro j x hx
  let i := L.indexAt x
  have hi : x ∈ L.domain i := L.mem_domain x
  have hd : x ∈ (L.homLine K).domain (i,j) := ⟨hi,hx⟩
  have hu := ((L.homLine K).mem_sections_iff.mp a.property (i,j) x hd).contMDiffAt
    (((L.homLine K).domain (i,j)).isOpen.mem_nhds hd)
  refine (hr i x hi).of_unit_mul hu
    (mt (((L.homLine K).coeff_eq_zero_iff a.val hd).mp) (hn x)) ?_
  filter_upwards [(L.domain i).isOpen.mem_nhds hi] with y hy
  rw [← he,Pi.mul_apply,L.homLine_coeff]
  simp only [Hom.mapSections_apply,coeff]
  have h := L.factor_ne_zero (L.mem_domain y) hy
  field_simp

end LineCocycle

end ComplexGeometry

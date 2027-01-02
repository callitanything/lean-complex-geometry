module

import ComplexGeometry.Surface.Intersection.Equation.IsolatedDivision
public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The short exact sequence for a proper intersection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (s : L.sections) (t : K.sections) (A : LineCocycle E M ν) (x : M)

variable {s t}

/-- At such a point the sections have no common zero nearby except possibly the point itself. -/
def IsolatedCommonZeroAt (s : L.sections) (t : K.sections) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, s.val y = 0 → t.val y = 0 → y = x

theorem isolatedCommonZeroAt_of_finite [T1Space M] (h : (commonZeros s t).Finite) :
    IsolatedCommonZeroAt s t x := by
  have ho := (h.sdiff (t := {x})).isClosed.isOpen_compl
  have hx : x ∈ (commonZeros s t \ {x})ᶜ := fun hx ↦ hx.2 rfl
  unfold IsolatedCommonZeroAt
  filter_upwards [ho.mem_nhds hx] with y hy hs ht
  exact Classical.byContradiction fun ne ↦ hy ⟨⟨hs,ht⟩,ne⟩

variable {x} [IsManifold 𝓘(ℂ,E) ∞ M] [T1Space M]

theorem IsolatedCommonZeroAt.dvd_of_dvd_mul (h : IsolatedCommonZeroAt s t x)
    (d : 2 ≤ finrank ℂ E) {z : holomorphicGerms E x}
    (hz : sectionGerm s x ∣ sectionGerm t x * z) : sectionGerm s x ∣ z := by
  refine holomorphicGerms.dvd_of_dvd_mul_of_isolated d
    (L.mem_sections_iff_at_index.mp s.property x) (K.mem_sections_iff_at_index.mp t.property x) ?_ hz
  unfold IsolatedCommonZeroAt at h
  filter_upwards [h,(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x),
    (K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x)] with y hy hL hK hs ht
  exact hy ((L.coeff_eq_zero_iff _ hL).mp hs) ((K.coeff_eq_zero_iff _ hK).mp ht)

variable [FiniteDimensional ℂ E]

theorem IsolatedCommonZeroAt.injective_divisorContract (h : IsolatedCommonZeroAt s t x)
    (d : 2 ≤ finrank ℂ E) : Injective (moduleStalkMap x (divisorContract s t A)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨u,rfl⟩ := surjective_divisorGerm s (K.homLine A) x v
  rw [divisorContract_divisorGerm,divisorGerm_eq_zero_iff] at hv
  exact (divisorGerm_eq_zero_iff _ _ _ _).mpr (h.dvd_of_dvd_mul d hv)

theorem mono_divisorContract (d : 2 ≤ finrank ℂ E)
    (hi : ∀ x, IsolatedCommonZeroAt s t x) : Mono (divisorContract s t A) :=
  mono_of_injective_moduleStalkMap _ (fun x ↦ (hi x).injective_divisorContract A d)

def intersectionSequence (s : L.sections) (t : K.sections) (A : LineCocycle E M ν) :
    ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  ShortComplex.mk _ _ (cokernel.condition (divisorContract s t A))

theorem shortExact_intersectionSequence (d : 2 ≤ finrank ℂ E)
    (hi : ∀ x, IsolatedCommonZeroAt s t x) :
    (intersectionSequence s t A).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (divisorContract s t A)))
    (mono_divisorContract A d hi) (inferInstanceAs (Epi (cokernel.π (divisorContract s t A))))

end LineCocycle

end ComplexGeometry

module

public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import ComplexGeometry.Sheaf.Coherent.Basic
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The stalk of the intersection module is the local intersection algebra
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

/-- The common zero module, with coefficients in a line. -/
abbrev intersectionModule := cokernel (divisorContract s t A)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem isCoherent_intersectionModule [T2Space M] : IsCoherent (intersectionModule s t A) :=
  Oka.Grauert.cokernel_coherent _ (isCoherent_divisorModule s (K.homLine A)).isFiniteType
    (isCoherent_divisorModule s A)

def intersectionGerm :
    holomorphicGerms E x →ₗ[ℂ] moduleStalk (intersectionModule s t A) x :=
  (moduleStalkMap x (cokernel.π (divisorContract s t A))).comp (divisorGerm s A x)

theorem surjective_intersectionGerm : Surjective (intersectionGerm s t A x) :=
  (surjective_moduleStalkMap x (cokernel.π (divisorContract s t A))).comp
    (surjective_divisorGerm s A x)

theorem intersectionGerm_eq_zero_iff (u : holomorphicGerms E x) :
    intersectionGerm s t A x u = 0 ↔ u ∈ intersectionIdeal s t x := by
  rw [intersectionGerm,LinearMap.comp_apply,exact_cokernel_moduleStalkMap,
    intersectionIdeal,Ideal.mem_span_pair]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨b,rfl⟩ := surjective_divisorGerm s (K.homLine A) x v
    rw [divisorContract_divisorGerm] at hv
    obtain ⟨a,ha⟩ := (divisorGerm_eq_zero_iff s A x (u - sectionGerm t x * b)).mp
      (by rw [map_sub,hv,sub_self])
    refine ⟨a,b,?_⟩
    rw [mul_comm a,mul_comm b,← ha,sub_add_cancel]
  · rintro ⟨a,b,rfl⟩
    refine ⟨divisorGerm s (K.homLine A) x b,?_⟩
    rw [divisorContract_divisorGerm,map_add,
      (divisorGerm_eq_zero_iff _ _ _ _).mpr (dvd_mul_left _ _),zero_add,mul_comm b]

/-- No transversality or reducedness is needed for the comparison of stalks. -/
def intersectionStalkEquiv :
    moduleStalk (intersectionModule s t A) x ≃ₗ[ℂ] IntersectionAlgebra s t x := by
  let f := intersectionGerm s t A x
  let g := (Ideal.Quotient.mkₐ ℂ (intersectionIdeal s t x)).toLinearMap
  have hg : Surjective g := Ideal.Quotient.mkₐ_surjective ℂ _
  have hfg : LinearMap.ker f = LinearMap.ker g := by
    ext u
    rw [LinearMap.mem_ker,LinearMap.mem_ker,intersectionGerm_eq_zero_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  exact ((f.quotKerEquivOfSurjective (surjective_intersectionGerm s t A x)).symm.trans
    (Submodule.quotEquivOfEq _ _ hfg)).trans (g.quotKerEquivOfSurjective hg)

theorem finrank_intersectionStalk :
    finrank ℂ (moduleStalk (intersectionModule s t A) x) = localIntersection s t x :=
  (intersectionStalkEquiv s t A x).finrank_eq

theorem subsingleton_intersectionStalk (hx : x ∉ commonZeros s t) :
    Subsingleton (moduleStalk (intersectionModule s t A) x) := by
  have : Subsingleton (IntersectionAlgebra s t x) := not_nontrivial_iff_subsingleton.mp
    (mt (nontrivial_intersectionAlgebra_iff s t x).mp hx)
  exact (intersectionStalkEquiv s t A x).injective.subsingleton

end LineCocycle

end ComplexGeometry

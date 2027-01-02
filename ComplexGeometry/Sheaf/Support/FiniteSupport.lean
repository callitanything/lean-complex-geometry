module

public import ComplexGeometry.Sheaf.Support.DiscreteStalks
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The Euler characteristic of a module with finite support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module
open Oka Oka.Transfer Oka.Grauert Oka.Grauert.AtPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {U V : Opens M} {x : M}
  {S : Set M}

variable (A) in
/-- The germ of a global section, viewed in degree zero. -/
def cohomologyZeroGerm (x : M) : moduleCohomology A 0 →ₗ[ℂ] moduleStalk A x where
  toFun v := moduleGerm A (show x ∈ (⊤ : Opens M) from trivial) (moduleCohomologyZero A v)
  map_add' v w := by rw [map_add,map_add]
  map_smul' c v := by rw [moduleCohomologyZero_smul,moduleGerm_scalarEnd]; rfl

theorem HasDiscreteStalkSupport.surjective_cohomologyZeroGerm
    (h : HasDiscreteStalkSupport A) (x : M) : Surjective (cohomologyZeroGerm A x) := by
  classical
  intro v
  obtain ⟨s,hs⟩ := h.exists_section (Pi.single x v)
  refine ⟨(moduleCohomologyZero A).symm s, ?_⟩
  change moduleGerm A _ (moduleCohomologyZero A _) = _
  rw [AddEquiv.apply_symm_apply,hs,Pi.single_eq_same]

theorem HasDiscreteStalkSupport.bijective_germs (h : HasDiscreteStalkSupport A)
    (hs : ∀ x ∉ S, Subsingleton (moduleStalk A x)) :
    Bijective (fun v : moduleCohomology A 0 ↦ fun x : S ↦ cohomologyZeroGerm A x.val v) := by
  classical
  constructor
  · intro v w he
    apply (moduleCohomologyZero A).injective
    apply eq_of_moduleGerm_eq
    intro x hx
    by_cases hx' : x ∈ S
    · exact congrFun he ⟨x,hx'⟩
    exact (hs x hx').elim _ _
  · intro z
    obtain ⟨s,ht⟩ := h.exists_section (fun x ↦ if hx : x ∈ S then z ⟨x,hx⟩ else 0)
    refine ⟨(moduleCohomologyZero A).symm s,?_⟩
    funext x
    change moduleGerm A _ (moduleCohomologyZero A _) = _
    rw [AddEquiv.apply_symm_apply,ht,dite_eq_left x.property]

/-- On a discrete support, degree zero consists of arbitrary families of germs. -/
def HasDiscreteStalkSupport.germsEquiv (h : HasDiscreteStalkSupport A)
    (hs : ∀ x ∉ S, Subsingleton (moduleStalk A x)) :
    moduleCohomology A 0 ≃ₗ[ℂ] (∀ x : S, moduleStalk A x.val) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun x : S ↦ cohomologyZeroGerm A x.val))
    (h.bijective_germs hs)

theorem HasDiscreteStalkSupport.finiteDimensional_moduleStalk (h : HasDiscreteStalkSupport A)
    [FiniteDimensional ℂ (moduleCohomology A 0)] (x : M) : FiniteDimensional ℂ (moduleStalk A x) :=
  Module.Finite.of_surjective _ (h.surjective_cohomologyZeroGerm x)

theorem moduleEulerChar_eq_sum_stalk [T1Space M] [FiniteDimensional ℂ (moduleCohomology A 0)]
    (hf : S.Finite) (hs : ∀ x ∉ S, Subsingleton (moduleStalk A x)) :
    moduleEulerChar A = ∑ᶠ x : M, (finrank ℂ (moduleStalk A x) : ℤ) := by
  classical
  have h := hasDiscreteStalkSupport_of_finite hf hs
  let := hf.fintype
  let : ∀ x : S, FiniteDimensional ℂ (moduleStalk A x.val) :=
    fun x ↦ h.finiteDimensional_moduleStalk x.val
  rw [h.moduleEulerChar_eq,(h.germsEquiv hs).finrank_eq,Module.finrank_pi_fintype,
    Nat.cast_sum, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  · exact (Finset.sum_set_coe (f := fun x ↦ (finrank ℂ (moduleStalk A x) : ℤ)) S)
  intro x hx
  rw [Finset.mem_coe,Set.Finite.mem_toFinset]
  by_contra h'
  have := hs x h'
  exact hx (by simp [finrank_zero_of_subsingleton])

end ComplexGeometry

module

public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank

/-!
# Specializing a stalk basis at the residue field
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory holomorphicGerms Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {x : X}

theorem value_eq_zero_of_mem_moduleFiberKernel
    (f : moduleStalk N x →ₗ[holomorphicGerms E x] holomorphicGerms E x)
    {v : moduleStalk N x} (h : v ∈ moduleFiberKernel N x) : value (f v) = 0 := by
  rw [moduleFiberKernel, Submodule.restrictScalars_mem] at h
  refine Submodule.smul_induction_on (p := fun t ↦ value (f t) = 0) h ?_ ?_
  · intro r hr v _
    rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,holomorphicGerms.isUnit_iff,not_not] at hr
    rw [map_smul,smul_eq_mul,map_mul,hr,zero_mul]
  · intro v w hv hw
    rw [map_add,map_add,hv,hw,zero_add]

variable {I : Type} [Fintype I] (a : Basis I (holomorphicGerms E x) (moduleStalk N x))

theorem linearIndependent_moduleFiberMap :
    LinearIndependent ℂ (fun i ↦ moduleFiberMap N x (a i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  have h : ∑ j, constants E x (c j) • a j ∈ moduleFiberKernel N x := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change moduleFiberMap N x _ = 0
    simp only [map_sum, moduleFiberMap_smul]
    exact he
  let f : moduleStalk N x →ₗ[holomorphicGerms E x] holomorphicGerms E x :=
    (LinearMap.proj i).comp a.equivFun.toLinearMap
  have hz := value_eq_zero_of_mem_moduleFiberKernel f h
  have hh (j : I) : f (a j) = if j = i then 1 else 0 :=
    a.equivFun_self j i
  simp only [map_sum,map_smul,hh,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hz
  exact hz

theorem span_moduleFiberMap_eq_top :
    Submodule.span ℂ (range fun i ↦ moduleFiberMap N x (a i)) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨w,rfl⟩ := (moduleFiberKernel N x).mkQ_surjective v
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i ↦ value (a.equivFun w i),?_⟩
  simpa only [map_sum,moduleFiberMap_smul] using
    congrArg (moduleFiberMap N x) (a.sum_equivFun w)

def moduleFiberBasis : Basis I ℂ (moduleFiber N x) :=
  Basis.mk (linearIndependent_moduleFiberMap a) (span_moduleFiberMap_eq_top a).ge

theorem moduleFiberBasis_apply (i : I) :
    moduleFiberBasis a i = moduleFiberMap N x (a i) := by
  simp [moduleFiberBasis]

end ComplexGeometry

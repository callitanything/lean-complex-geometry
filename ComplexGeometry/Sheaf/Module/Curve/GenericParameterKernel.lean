module

import ComplexGeometry.Curve.Germ.EvaluatedRank
public import Mathlib.Topology.DiscreteSubset
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Module.Coordinates.GermCombination
public import ComplexGeometry.Sheaf.Module.Curve.StalkParameter
public import Mathlib.LinearAlgebra.Matrix.Rank
import ComplexGeometry.Curve.Germ.Principal
import ComplexGeometry.Manifold.Germ.GermCoordinates
import ComplexGeometry.Sheaf.Module.Coordinates.GermRelations
import ComplexGeometry.Sheaf.Module.Coordinates.TupleStalkBasis

/-!
# Vanishing of the parameter kernel away from a closed discrete set

On a punctured neighborhood of each point the rank of the relation
matrix does not drop under evaluation. The dimension of the fiber is
then at most the rank of the stalk, which leaves no parameter kernel.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module holomorphicGerms
open scoped moduleStalk

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

open HolomorphicModule

variable {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}

/-- The fiber is a quotient of the cokernel of the evaluated relations. -/
theorem finrank_moduleFiber_add_rank_le {U V : Opens B} {I J : Type} [Fintype I] [Fintype J]
    {s : I → onOpen N U} (hs : Oka.Stein.Thickening.Generates N s) (e : V ≤ U)
    (A : Matrix I J (HolomorphicFunction ℂ V)) {y : B} (hy : y ∈ V)
    (hA : ∀ j, (fun i ↦ ofOpen ℂ hy (A i j)) ∈ (germCombination s (e hy)).ker) :
    finrank ℂ (moduleFiber N y) + (A.map fun f ↦ f ⟨y,hy⟩).rank ≤ Fintype.card I := by
  classical
  let g : (I → ℂ) →ₗ[ℂ] moduleFiber N y :=
    Fintype.linearCombination ℂ fun i ↦ moduleFiberMap N y (germMap N (e hy) (s i))
  have hg (a : I → holomorphicGerms ℂ y) :
      g (fun i ↦ value (a i)) = moduleFiberMap N y (germCombination s (e hy) a) := by
    rw [germCombination_apply, map_sum]
    simp only [moduleFiberMap_smul]
    exact Fintype.linearCombination_apply _ _ _
  have hsur : Surjective g := by
    intro v
    obtain ⟨w,rfl⟩ := (moduleFiberKernel N y).mkQ_surjective v
    obtain ⟨a,rfl⟩ := surjective_germCombination hs (e hy) w
    exact ⟨_,hg a⟩
  let M := A.map fun f ↦ f ⟨y,hy⟩
  have hle : Submodule.span ℂ (range M.col) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h := hg (fun i ↦ ofOpen ℂ hy (A i j))
    rw [LinearMap.mem_ker.mp (hA j), map_zero] at h
    simp only [value_ofOpen] at h
    exact LinearMap.mem_ker.mpr h
  have hr := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_pi] at hr
  rw [← hr, ← Matrix.finrank_span_range_col]
  exact Nat.add_le_add_left (Submodule.finrank_mono hle) _

/-- The points where a coherent module on a curve has torsion form a closed
discrete set. The parameter kernel is finite-dimensional, so dimension zero
means that multiplication by the parameter is injective. -/
theorem IsCoherent.eventually_finrank_moduleParameterKernel_eq_zero (hc : IsCoherent N) :
    ∀ᶠ b in Filter.codiscrete B, finrank ℂ (moduleParameterKernel N b) = 0 := by
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro x
  obtain ⟨U,hx,I,hI,s,hs⟩ := Oka.Stein.Thickening.generating hc.1 x
  obtain ⟨V,e,hv,J,hJ,A,hA⟩ := exists_matrix_of_germ_relations hc s hx
  filter_upwards [eventually_rank_ofOpen_le_rank_value A hv,
    nhdsWithin_le_nhds (V.isOpen.mem_nhds hv)] with y hr hy
  let := isPrincipalIdealRing_curve y
  let f := germCombination (N := N) s (e hy)
  have h := f.ker.finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective (surjective_germCombination hs (e hy))).finrank_eq,
    hA y hy, Matrix.finrank_span_range_col, finrank_pi] at h
  have hu := finrank_moduleFiber_add_rank_le hs e A hy (fun j ↦ by
    rw [hA y hy]
    exact Submodule.subset_span ⟨j,rfl⟩)
  have hk := (finiteDimensional_moduleParameterKernel y hc.isFiniteType).2.2
  have hr' := hr hy
  change finrank ℂ (moduleParameterKernel N y) = 0
  omega

end ComplexGeometry

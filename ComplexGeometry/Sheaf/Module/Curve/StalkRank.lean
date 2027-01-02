module

import ComplexGeometry.Sheaf.Module.Coordinates.GermRelations
import ComplexGeometry.Curve.Germ.MatrixRank
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
public import Mathlib.LinearAlgebra.Matrix.Rank
import ComplexGeometry.Curve.Germ.Principal
import ComplexGeometry.Manifold.Germ.GermCoordinates
import ComplexGeometry.Sheaf.Module.Coordinates.TupleStalkBasis

/-!
# The rank over each local ring of a coherent module on a complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module holomorphicGerms
open scoped moduleStalk

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}

open HolomorphicModule

theorem exists_matrix_finrank_stalk (hc : IsCoherent N) (x : B) :
    ∃ (V : Opens B) (_ : x ∈ V) (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (A : Matrix I J (HolomorphicFunction ℂ V)), ∀ y : B, ∀ hy : y ∈ V,
        finrank (holomorphicGerms ℂ y) (moduleStalk N y) + (A.map (ofOpen ℂ hy)).rank =
          Fintype.card I := by
  obtain ⟨U,hx,I,hI,s,hs⟩ := Oka.Stein.Thickening.generating hc.1 x
  obtain ⟨V,e,hv,J,hJ,A,hA⟩ := exists_matrix_of_germ_relations hc s hx
  refine ⟨V,hv,I,J,hI,hJ,A,fun y hy ↦ ?_⟩
  let := isPrincipalIdealRing_curve y
  let f := germCombination (N := N) s (e hy)
  have h := f.ker.finrank_quotient_add_finrank
  rw [(f.quotKerEquivOfSurjective (surjective_germCombination hs (e hy))).finrank_eq,
    hA y hy, Matrix.finrank_span_range_col] at h
  simpa only [Module.finrank_pi] using h

theorem isLocallyConstant_finrank_moduleStalk (hc : IsCoherent N) :
    IsLocallyConstant (fun b : B ↦ finrank (holomorphicGerms ℂ b) (moduleStalk N b)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  obtain ⟨V,hx,I,J,hI,hJ,A,h⟩ := exists_matrix_finrank_stalk hc x
  filter_upwards [V.isOpen.mem_nhds hx, eventually_rank_ofOpen_eq A hx] with y hy he
  have hh := h y hy
  rw [he hy] at hh
  exact Nat.add_right_cancel (hh.trans (h x hx).symm)

end ComplexGeometry

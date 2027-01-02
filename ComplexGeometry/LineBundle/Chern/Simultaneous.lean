module

public import ComplexGeometry.LineBundle.Chern.Difference
import ComplexGeometry.Manifold.Product.ComplexProductModel
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.LineBundle.Chern.Multiple

/-!
# A common comparison coefficient on two different bases

Pull a pair of lines to the product and tensor them. Restricting to the
two slices removes the other factor because it comes from a point.
-/

public section

open CategoryTheory Bundle TauCeti TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

open Singular

variable {E F ι κ : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [ParacompactSpace N]
  (L : LineCocycle E M ι) (K : LineCocycle F N κ)

attribute [local instance] productCharts

theorem exists_common_chernDifference
    [ConnectedSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [ConnectedSpace N] [LocallyCompactSpace N] [SecondCountableTopology N] :
    ∃ m : ℤ, L.chernDifference m = 0 ∧ K.chernDifference m = 0 := by
  let x : M := Classical.choice inferInstance
  let y : N := Classical.choice inferInstance
  let A := L.pullback (contMDiff_product_fst (D := F) (B := N))
  let D := K.pullback (contMDiff_product_snd (F := E) (X := M))
  let J := A.tensor D
  obtain ⟨m, hm⟩ := J.exists_zsmul_eulerClass
  have hj : J.chernDifference m = 0 := sub_eq_zero.mpr hm.symm
  refine ⟨m, ?_, ?_⟩
  · have h := J.chernDifference_pullback (contMDiff_product_incl (F := E) (X := M) (D := F) y) m
    rw [hj, map_zero] at h
    unfold J at h
    rw [pullback_tensor, chernDifference_tensor] at h
    change L.chernDifference m + (K.pullback
      (contMDiff_const (c := y) (I := 𝓘(ℂ,E)) (M := M))).chernDifference m = 0 at h
    rwa [chernDifference_const, add_zero] at h
  · have hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E × F) ∞ (fun y : N ↦ (x,y)) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_const.prodMk contMDiff_id
    have h := J.chernDifference_pullback hi m
    rw [hj, map_zero] at h
    unfold J at h
    rw [pullback_tensor, chernDifference_tensor] at h
    change (L.pullback
      (contMDiff_const (c := x) (I := 𝓘(ℂ,F)) (M := N))).chernDifference m +
        K.chernDifference m = 0 at h
    rwa [chernDifference_const, zero_add] at h

end ComplexGeometry.LineCocycle

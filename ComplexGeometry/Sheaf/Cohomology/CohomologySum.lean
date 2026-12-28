module

public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Cohomology of finite direct sums

Use the induced maps of the categorical projections. This also
specifies the components after transporting along an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {ι : Type} [Finite ι] (q : ℕ)
  (N : ι → SheafOfModules.{0} (holomorphicStructureSheaf E M))

private def cohomologyMapAdd {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)} :
    (A ⟶ B) →+ (moduleCohomology A q →ₗ[ℂ] moduleCohomology B q) :=
  AddMonoidHom.mk' (moduleCohomologyMap q) (moduleCohomologyMap_add q)

/-- Cohomology commutes with finite direct sums. -/
def moduleCohomologySum :
    moduleCohomology (⨁ N) q ≃ₗ[ℂ] ((i : ι) → moduleCohomology (N i) q) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i ↦
    moduleCohomologyMap q (biproduct.π N i)) (by
      classical
      let := Fintype.ofFinite ι
      let P := LinearMap.pi fun i ↦ moduleCohomologyMap q (biproduct.π N i)
      let S := fun (v : (i : ι) → moduleCohomology (N i) q) ↦
        ∑ i, moduleCohomologyMap q (biproduct.ι N i) (v i)
      have hleft (x : moduleCohomology (⨁ N) q) : S (P x) = x := by
        have h := congrArg (fun f ↦ moduleCohomologyMap q f x) (biproduct.total (f := N))
        rw [show moduleCohomologyMap q (∑ i, biproduct.π N i ≫ biproduct.ι N i) =
          ∑ i, moduleCohomologyMap q (biproduct.π N i ≫ biproduct.ι N i) from
          map_sum (cohomologyMapAdd q) _ _] at h
        change (∑ i, moduleCohomologyMap q (biproduct.ι N i)
          (moduleCohomologyMap q (biproduct.π N i) x)) = x
        calc
          _ = ∑ i, moduleCohomologyMap q (biproduct.π N i ≫ biproduct.ι N i) x := by
            apply Finset.sum_congr rfl
            intro i _
            exact (moduleCohomologyMap_comp q _ _ x).symm
          _ = moduleCohomologyMap q (𝟙 (⨁ N)) x := by simpa only [LinearMap.sum_apply] using h
          _ = x := moduleCohomologyMap_id q x
      have hright (v : (i : ι) → moduleCohomology (N i) q) : P (S v) = v := by
        funext j
        change moduleCohomologyMap q (biproduct.π N j) (∑ i,
          moduleCohomologyMap q (biproduct.ι N i) (v i)) = v j
        rw [map_sum]
        simp only [← moduleCohomologyMap_comp]
        calc
          _ = moduleCohomologyMap q (biproduct.ι N j ≫ biproduct.π N j) (v j) := by
            apply Finset.sum_eq_single j
            · intro i _ hij
              rw [biproduct.ι_π_ne N hij]
              change (cohomologyMapAdd q 0) (v i) = 0
              rw [map_zero]
              rfl
            · simp
          _ = v j := by rw [biproduct.ι_π_self, moduleCohomologyMap_id]
      exact ⟨fun x y h ↦ (hleft x).symm.trans ((congrArg S h).trans (hleft y)),
        fun v ↦ ⟨S v, hright v⟩⟩
    )

theorem moduleCohomologySum_apply (x : moduleCohomology (⨁ N) q) (i : ι) :
    moduleCohomologySum q N x i = moduleCohomologyMap q (biproduct.π N i) x := by
  rfl

end ComplexGeometry

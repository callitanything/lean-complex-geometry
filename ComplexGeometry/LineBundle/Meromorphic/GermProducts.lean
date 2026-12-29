module

public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Divisor.Weight.WeightedTensor

/-!
# Linear combinations and products of germs in preferred frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

/-- Take the germ of the coefficient in the preferred frame. -/
def sectionGermLinear (L : LineCocycle E M ι) (x : M) :
    L.sections →ₗ[ℂ] holomorphicGerms E x where
  toFun s := sectionGerm s x
  map_add' s t := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards with y
    exact mul_add _ _ _
  map_smul' c s := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards with y
    change L.factor _ _ _ * (c * s.val y) = c * (L.factor _ _ _ * s.val y)
    ring

variable {I : Type*} [Fintype I] {κ : I → Type*}
  (A : ∀ i, LineCocycle E M (κ i)) (s : ∀ i, (A i).sections) (u : I → ℕ)

theorem sectionGerm_eq_product (t : L.sections) (x : M)
    (h : ∀ y, L.coeff t.val (L.indexAt x) y =
      ∏ i, (A i).coeff (s i).val ((A i).indexAt x) y ^ u i) :
    sectionGerm t x = ∏ i, sectionGerm (s i) x ^ u i := by
  classical
  have he : L.coeff t.val (L.indexAt x) =
      ∏ i, (A i).coeff (s i).val ((A i).indexAt x) ^ u i := by
    funext y
    simpa only [Finset.prod_apply, Pi.pow_apply] using h y
  apply Subtype.ext
  change Germ.coeRingHom (𝓝 x) (L.coeff t.val (L.indexAt x)) = _
  rw [he, map_prod]
  simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, map_pow]
  rfl

theorem sectionGerm_weightedSection (x : M) :
    sectionGerm (weightedSection A s u) x = ∏ i, sectionGerm (s i) x ^ u i :=
  sectionGerm_eq_product A s u _ x (coeff_weightedTensor A s u (fun i ↦ (A i).indexAt x))

end ComplexGeometry.LineCocycle

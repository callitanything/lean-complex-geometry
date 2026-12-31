module

public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor products in a local frame

Where the second factor has a frame `s`, every section of the product is
uniquely a sum of `aᵢ ⊗ sᵢ`. Thus the product is locally a direct sum of
copies of the first factor. No condition is imposed on the first factor.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite Function
open scoped Manifold ContDiff TensorProduct

namespace ComplexGeometry.HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V W : Opens X}

variable {I : Type} [Fintype I] {s : I → onOpen B U}

variable (A) in
/-- The sum of `aᵢ ⊗ sᵢ` for sections `s` of the second factor. -/
def frameTensor (s : I → onOpen B U) (h : V ≤ U) :
    (I → onOpen A V) →ₗ[HolomorphicFunction E V] onOpen (moduleTensor A B) V :=
  ∑ i, ((sectionTensorLinear A B V).flip (restrict B h (s i))).comp (LinearMap.proj i)

theorem frameTensor_apply (h : V ≤ U) (a : I → onOpen A V) :
    frameTensor A s h a = ∑ i, sectionTensor (a i) (restrict B h (s i)) := by
  rw [frameTensor,LinearMap.sum_apply]
  rfl

theorem restrict_frameTensor (h : V ≤ U) (k : W ≤ V) (a : I → onOpen A V) :
    restrict (moduleTensor A B) k (frameTensor A s h a) =
      frameTensor A s (k.trans h) (fun i ↦ restrict A k (a i)) := by
  rw [frameTensor_apply,frameTensor_apply,map_sum]
  simp only [restrict_sectionTensor,restrict_restrict]

theorem toModuleTensor_sum (h : V ≤ U) (a : I → onOpen A V) :
    toModuleTensor A B V (∑ i, a i ⊗ₜ restrict B h (s i)) = frameTensor A s h a := by
  rw [map_sum,frameTensor_apply]
  rfl

theorem IsFreeTuple.basis_apply (hs : IsFreeTuple s) (i : I) : hs.basis i = s i :=
  Module.Basis.mk_apply _ _ i

/-- Tuples and tensors correspond where the second factor has a frame. -/
def tupleTensorEquiv (hs : IsFreeTuple s) (h : V ≤ U) :
    (I → onOpen A V) ≃ₗ[HolomorphicFunction E V]
      onOpen A V ⊗[HolomorphicFunction E V] onOpen B V := by
  classical
  exact (Finsupp.linearEquivFunOnFinite (HolomorphicFunction E V) (onOpen A V) I).symm.trans
    (TensorProduct.equivFinsuppOfBasisRight (M := onOpen A V) (hs.restrict h).basis).symm

theorem tupleTensorEquiv_apply (hs : IsFreeTuple s) (h : V ≤ U) (a : I → onOpen A V) :
    tupleTensorEquiv hs h a = ∑ i, a i ⊗ₜ restrict B h (s i) := by
  classical
  refine (TensorProduct.equivFinsuppOfBasisRight_symm_apply _ _).trans ?_
  refine (Finsupp.sum_fintype _ _ fun i ↦
    TensorProduct.zero_tmul (R := HolomorphicFunction E V) (onOpen A V)
      ((hs.restrict h).basis i)).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsFreeTuple.basis_apply]
  rfl

theorem injective_frameTensor (hs : IsFreeTuple s) (h : V ≤ U) :
    Injective (frameTensor A s h) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [← toModuleTensor_sum] at ha
  choose D hD hx hz using fun x : V ↦ exists_restrictTensor_eq_zero ha x.property
  funext i
  apply eq_of_locally_eq A D hD (fun x hx' ↦ Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx _⟩)
  intro x
  have h0 := hz x
  rw [map_sum] at h0
  have h1 : tupleTensorEquiv hs ((hD x).trans h) (fun i ↦ restrict A (hD x) (a i)) = 0 := by
    rw [tupleTensorEquiv_apply,← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Eq.trans ?_ (TensorProduct.map_tmul (restrict A (hD x)) (restrict B (hD x)) _ _).symm
    rw [restrict_restrict]
  rw [Pi.zero_apply,map_zero]
  exact congrFun ((LinearEquiv.map_eq_zero_iff _).mp h1) i

/-- In a frame of the second factor the sections of the product are tuples of
sections of the first factor. -/
theorem bijective_frameTensor (hs : IsFreeTuple s) (h : V ≤ U) :
    Bijective (frameTensor A s h) := by
  refine ⟨injective_frameTensor hs h,fun t ↦ ?_⟩
  choose D hD hx z hz using fun x : V ↦ exists_toModuleTensor t x.property
  choose a ha using fun x : V ↦ (tupleTensorEquiv hs ((hD x).trans h)).surjective (z x)
  simp only [tupleTensorEquiv_apply] at ha
  have hc : V ≤ iSup D := fun x hx' ↦ Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx _⟩
  have he (x : V) : frameTensor A s ((hD x).trans h) (a x) = restrict (moduleTensor A B) (hD x) t := by
    rw [← toModuleTensor_sum,ha,hz]
  have hg (i : I) := existsUnique_gluing A D hD hc (fun x ↦ a x i) (by
    intro x y
    have hxy : (fun i ↦ restrict A (inf_le_left : D x ⊓ D y ≤ D x) (a x i)) =
        fun i ↦ restrict A (inf_le_right : D x ⊓ D y ≤ D y) (a y i) := by
      apply injective_frameTensor hs (inf_le_left.trans ((hD x).trans h))
      refine (restrict_frameTensor ((hD x).trans h) inf_le_left (a x)).symm.trans ?_
      refine Eq.trans ?_ (restrict_frameTensor ((hD y).trans h) inf_le_right (a y))
      rw [he,he,restrict_restrict,restrict_restrict]
    exact congrFun hxy i)
  choose b hb using fun i ↦ (hg i).exists
  refine ⟨b,eq_of_locally_eq (moduleTensor A B) D hD hc fun x ↦ ?_⟩
  rw [restrict_frameTensor,← he]
  exact congrArg _ (funext fun i ↦ hb i x)

variable (A) in
/-- Sections of the product in a frame of the second factor. -/
def frameTensorEquiv (hs : IsFreeTuple s) (h : V ≤ U) :
    (I → onOpen A V) ≃ₗ[HolomorphicFunction E V] onOpen (moduleTensor A B) V :=
  LinearEquiv.ofBijective (frameTensor A s h) (bijective_frameTensor hs h)

theorem frameTensorEquiv_apply (hs : IsFreeTuple s) (h : V ≤ U) (a : I → onOpen A V) :
    frameTensorEquiv A hs h a = ∑ i, sectionTensor (a i) (restrict B h (s i)) :=
  frameTensor_apply h a

end ComplexGeometry.HolomorphicModule

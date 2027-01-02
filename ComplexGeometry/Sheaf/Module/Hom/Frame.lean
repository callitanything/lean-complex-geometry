module

public import ComplexGeometry.Sheaf.Module.Hom.Maps
import ComplexGeometry.Sheaf.Module.Tensor.Frame
import ComplexGeometry.Sheaf.Module.Coordinates.TupleRestriction
import ComplexGeometry.Sheaf.Module.Coordinates.TupleLocalTest
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalComparison
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleCoordinates

/-!
# Homomorphisms and the dual in a local frame

A homomorphism is given by its values on a frame of the source. The dual
frame consists of the coordinate functions. If the source has local frames,
homomorphisms to `P` are `P ⊗ N^∨`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite Function
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HolomorphicModule

namespace HolomorphicModule

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {N P : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V W : Opens X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- The homomorphism with given values on a frame. -/
def frameHom (hs : IsFreeTuple s) (h : V ≤ U) (b : I → onOpen P V) : onOpen (moduleHom N P) V :=
  homSection
    (fun W k ↦ ∑ i, LinearMap.smulRight
      ((LinearMap.proj i).comp (hs.coeff (k.trans h)).toLinearMap) (restrict P k (b i)))
    (fun {W Z} k j a ↦ by
      simp only [LinearMap.sum_apply,map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine ((restrict P j).map_smulₛₗ (hs.coeff (k.trans h) a i) _).trans ?_
      rw [restrict_restrict]
      exact congrArg (fun r : HolomorphicFunction E Z ↦ r • restrict P (j.trans k) (b i))
        (hs.coeff_restrict (k.trans h) j a i).symm)

theorem homAt_frameHom (hs : IsFreeTuple s) (h : V ≤ U) (b : I → onOpen P V) (k : W ≤ V)
    (a : onOpen N W) :
    homAt (frameHom hs h b) k a = ∑ i, hs.coeff (k.trans h) a i • restrict P k (b i) := by
  refine (homAt_homSection _ _ k a).trans ?_
  rw [LinearMap.sum_apply]
  rfl

theorem IsFreeTuple.coeff_frame [DecidableEq I] (hs : IsFreeTuple s) (h : V ≤ U) (i : I) :
    hs.coeff h (HolomorphicModule.restrict N h (s i)) = Pi.single i 1 :=
  funext fun j ↦ (hs.coeff_self h i j).trans (by rw [Pi.single_apply])

theorem homAt_frameHom_frame [DecidableEq I] (hs : IsFreeTuple s) (h : V ≤ U)
    (b : I → onOpen P V) (i : I) : homAt (frameHom hs h b) le_rfl (restrict N h (s i)) = b i := by
  rw [homAt_frameHom,hs.coeff_frame h i,Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj,zero_smul])
    (fun hi ↦ absurd (Finset.mem_univ i) hi),Pi.single_eq_same,one_smul,restrict_self]

theorem frameHom_homAt (hs : IsFreeTuple s) (h : V ≤ U) (u : onOpen (moduleHom N P) V) :
    frameHom hs h (fun i ↦ homAt u le_rfl (restrict N h (s i))) = u := by
  apply hom_section_ext
  intro W k a
  rw [homAt_frameHom]
  conv_rhs => rw [← hs.sum_coeff (k.trans h) a,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,restrict_homAt,restrict_restrict]

variable (P) in
/-- Homomorphisms as tuples of values on a frame of the source. -/
def frameHomEquiv (hs : IsFreeTuple s) (h : V ≤ U) :
    onOpen (moduleHom N P) V ≃ₗ[HolomorphicFunction E V] (I → onOpen P V) where
  toFun u i := homAt u le_rfl (restrict N h (s i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := frameHom hs h
  left_inv := frameHom_homAt hs h
  right_inv b := by
    classical
    exact funext (homAt_frameHom_frame hs h b)

/-- The coordinate functions of a frame. -/
def dualFrame [DecidableEq I] (hs : IsFreeTuple s) (i : I) : onOpen (moduleDual N) U :=
  frameHom hs le_rfl (fun j ↦ functionSection
    (Pi.single (M := fun _ : I ↦ HolomorphicFunction E U) i 1 j))

theorem dualAt_dualFrame [DecidableEq I] (hs : IsFreeTuple s) (i : I) (h : V ≤ U) (a : onOpen N V) :
    dualAt (dualFrame hs i) h a = hs.coeff h a i := by
  change (homAt (dualFrame hs i) h a : onOpen (unitModule E X) V) = hs.coeff h a i
  refine (homAt_frameHom hs le_rfl _ h a).trans ?_
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · rw [Pi.single_eq_of_ne hj]
    exact (congrArg (hs.coeff h a j • ·) (map_zero (restrict (unitModule E X) h))).trans (smul_zero _)
  · rw [Pi.single_eq_same]
    exact (congrArg (fun r : HolomorphicFunction E V ↦ hs.coeff h a i * r)
      (map_one (holomorphicRestrict (E := E) h))).trans (mul_one _)

theorem sum_smul_dualFrame [DecidableEq I] (hs : IsFreeTuple s) (h : V ≤ U)
    (f : I → HolomorphicFunction E V) :
    ∑ i, f i • restrict (moduleDual N) h (dualFrame hs i) =
      (frameHomEquiv (unitModule E X) hs h).symm f := by
  apply (frameHomEquiv (unitModule E X) hs h).injective
  rw [LinearEquiv.apply_symm_apply,map_sum]
  funext j
  rw [Finset.sum_apply]
  have he (i : I) : (frameHomEquiv (unitModule E X) hs h
      (f i • restrict (moduleDual N) h (dualFrame hs i))) j =
        (show onOpen (unitModule E X) V from f i * Pi.single (M := fun _ ↦ HolomorphicFunction E V) j 1 i) := by
    rw [map_smul]
    refine congrArg (fun r : HolomorphicFunction E V ↦ f i * r) ?_
    refine (dualAt_dualFrame hs i (le_rfl.trans h) (restrict N h (s j))).trans ?_
    exact congrFun (hs.coeff_frame h j) i
  refine (Finset.sum_congr rfl fun i _ ↦ he i).trans ?_
  refine (Finset.sum_eq_single j (fun i _ hi ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
  · rw [Pi.single_eq_of_ne hi]
    exact mul_zero (f i)
  · rw [Pi.single_eq_same]
    exact mul_one (f j)

/-- The dual of a frame is a frame of the dual. -/
theorem isFreeTuple_dualFrame [DecidableEq I] (hs : IsFreeTuple s) : IsFreeTuple (dualFrame hs) :=
  isFreeTuple_of_locally_bijective fun _ hx ↦ ⟨U,hx,fun V e _ ↦ by
    rw [funext (sum_smul_dualFrame hs e)]
    exact (frameHomEquiv (unitModule E X) hs e).symm.bijective⟩

/-- The dual of a locally framed module has local frames of the same rank. -/
theorem HasLocalFrames.moduleDual {r : ℕ} (hf : HasLocalFrames N r) :
    HasLocalFrames (moduleDual N) r := fun x ↦ by
  obtain ⟨U,hx,s,hs⟩ := hf x
  exact ⟨U,hx,_,isFreeTuple_dualFrame hs⟩

theorem bijective_tensorDualToHom (hs : IsFreeTuple s) (h : V ≤ U) :
    Bijective ((tensorDualToHom N P).val.app (op V)) := by
  classical
  let f := frameTensorEquiv P (isFreeTuple_dualFrame hs) h
  have he : ⇑(frameHomEquiv P hs h) ∘ (⇑((tensorDualToHom N P).val.app (op V)) ∘ ⇑f) = id := by
    funext b
    funext j
    have h₁ : (tensorDualToHom N P).val.app (op V) (f b) =
        ∑ i, rankOneHom (b i) (restrict (moduleDual N) h (dualFrame hs i)) := by
      rw [frameTensorEquiv_apply,map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ tensorDualToHom_sectionTensor _ _
    refine (congrArg (fun u : onOpen (moduleHom N P) V ↦ frameHomEquiv P hs h u j) h₁).trans ?_
    rw [map_sum,Finset.sum_apply]
    have hi (i : I) : (frameHomEquiv P hs h
        (rankOneHom (b i) (restrict (moduleDual N) h (dualFrame hs i)))) j =
          Pi.single (M := fun _ ↦ HolomorphicFunction E V) j 1 i • b i := by
      refine (homAt_rankOneHom _ _ le_rfl _).trans ?_
      rw [restrict_self]
      refine congrArg (fun r : HolomorphicFunction E V ↦ r • b i) ?_
      exact (dualAt_dualFrame hs i (le_rfl.trans h) (restrict N h (s j))).trans
        (congrFun (hs.coeff_frame h j) i)
    refine (Finset.sum_congr rfl fun i _ ↦ hi i).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi,zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),Pi.single_eq_same,one_smul]
    rfl
  have hb : Bijective (⇑((tensorDualToHom N P).val.app (op V)) ∘ ⇑f) :=
    (Bijective.of_comp_iff' (frameHomEquiv P hs h).bijective _).mp (by rw [he]; exact bijective_id)
  exact (Bijective.of_comp_iff _ f.bijective).mp hb

end HolomorphicModule

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (P : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {U : Opens X} {r : ℕ}

/-- For a source with local frames, `P ⊗ N^∨` is the module of homomorphisms. -/
def tensorDualIso (hf : HasLocalFrames N r) : moduleTensor P (moduleDual N) ≅ moduleHom N P :=
  isoOfBasis (fun U ↦ ((tensorDualToHom N P).val.app (op U)).hom)
    (fun _ _ i t ↦ restrict_app (tensorDualToHom N P) i t)
    (fun U x hx ↦ by
      obtain ⟨W,hW,s,hs⟩ := hf x
      exact ⟨U ⊓ W,⟨hx,hW⟩,inf_le_left,bijective_tensorDualToHom hs inf_le_right⟩)

theorem tensorDualIso_sectionTensor (hf : HasLocalFrames N r) (b : onOpen P U)
    (u : onOpen (moduleDual N) U) :
    (tensorDualIso P hf).hom.val.app (op U) (sectionTensor b u) = rankOneHom b u :=
  (isoOfBasis_hom_apply _ _ _ U _).trans (tensorDualToHom_sectionTensor b u)

end ComplexGeometry

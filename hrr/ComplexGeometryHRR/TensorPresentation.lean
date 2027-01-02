module

public import ANNS.ChapterIII.TensorSheaf
public import AtiyahSinger.Topology.BundleTensorKZero
public import ComplexGeometryHRR.BundleChern
public import ComplexGeometryHRR.SectionContinuity
public import AtiyahSinger.Topology.KZeroRing

@[expose] public section

/-!
# The class of a tensor product of holomorphic bundles

The holomorphic tensor product and the topological tensor product have the same fibers. The
identity map between them is continuous, so the class in K-theory is the product.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.RankDescent
open HolBundle HolBundle.Presentation
open scoped TensorProduct Topology

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r s : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)]
  {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (TotalSpace (H s) W)]
  (P : HolBundle.Presentation A V r) (Q : HolBundle.Presentation A W s)

/-- The tensor product of two holomorphic sections is holomorphic. -/
theorem isSection_tensor {T : Opens X} {v : ∀ y : T, V y.val} {w : ∀ y : T, W y.val}
    (hv : P.IsSection T v) (hw : Q.IsSection T w) :
    (Tensor.bundle P Q).data.IsSection T (fun y ↦ v y ⊗ₜ[ℂ] w y) := by
  have h := (Tensor.bundle P Q).data.ev_section
    ((Tensor.iso P Q).hom.val.app (op T) (pureTensor (P.ofSection hv) (Q.ofSection hw)))
  have he : (Tensor.bundle P Q).data.predicate.ev ((Tensor.iso P Q).hom.val.app (op T)
      (pureTensor (P.ofSection hv) (Q.ofSection hw))) = fun y ↦ v y ⊗ₜ[ℂ] w y := by
    funext y
    refine (Tensor.iso_pure P Q _ _ y).trans ?_
    rw [P.ev_ofSection hv, Q.ev_ofSection hw]
  rwa [he] at h

attribute [local instance] tensorTopology isFiniteRank_tensor

/-- A vector in terms of the frame vectors at its base point. -/
theorem eq_sum_write {x : X} (i : P.I) (hi : x ∈ P.U i) (v : V x) :
    v = ∑ a : Fin r, P.read i x v a • P.write i x (Pi.single a 1) := by
  conv_lhs => rw [← P.write_read hi v, pi_eq_sum_univ' (P.read i x v)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _

/-- A tensor product of vectors, written in products of frame vectors. -/
theorem tmul_eq_sum_write {x : X} (i : P.I) (j : Q.I) (hi : x ∈ P.U i) (hj : x ∈ Q.U j)
    (v : V x) (w : W x) :
    v ⊗ₜ[ℂ] w = ∑ a : Fin r, ∑ b : Fin s, (P.read i x v a * Q.read j x w b) •
      (P.write i x (Pi.single a 1) ⊗ₜ[ℂ] Q.write j x (Pi.single b 1)) := by
  conv_lhs => rw [eq_sum_write P i hi v, eq_sum_write Q j hj w]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
  exact Finset.sum_comm

/-- The identity from the topological tensor product to the holomorphic one is continuous. -/
theorem continuous_tensor_id :
    letI := modelTopology (H r) V
    letI := modelTopology (H s) W
    letI := modelTopology (H (r * s)) (Tensor.bundle P Q).V
    Continuous (fun z : TotalSpace Unit (fun x ↦ V x ⊗[ℂ] W x) ↦
      (⟨z.proj, z.snd⟩ : TotalSpace Unit (Tensor.bundle P Q).V)) := by
  let := modelTopology (H r) V
  let := modelTopology (H s) W
  let := modelTopology (H (r * s)) (Tensor.bundle P Q).V
  refine continuous_iSup_dom.mpr fun m ↦ continuous_coinduced_dom.mpr ?_
  let D := TotalSpace Unit (fun x ↦ (Fin m → V x) × (Fin m → W x))
  let : TopologicalSpace D := TopologicalSpace.induced
    (fun z : D ↦ (z.proj, (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit V)),
      (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit W)))) inferInstance
  have hD : Continuous (fun z : D ↦ (z.proj,
      (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit V)),
      (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit W)))) := continuous_induced_dom
  have hV (l : Fin m) : Continuous (fun z : D ↦ (⟨z.proj, z.snd.1 l⟩ : TotalSpace (H r) V)) :=
    continuous_induced_dom.comp ((continuous_apply l).comp hD.snd.fst)
  have hW (l : Fin m) : Continuous (fun z : D ↦ (⟨z.proj, z.snd.2 l⟩ : TotalSpace (H s) W)) :=
    continuous_induced_dom.comp ((continuous_apply l).comp hD.snd.snd)
  refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)
  obtain ⟨i, hi⟩ := P.cover z₀.proj
  obtain ⟨j, hj⟩ := Q.cover z₀.proj
  have hrV (l : Fin m) : ContinuousAt (fun z : D ↦ P.read i z.proj (z.snd.1 l)) z₀ :=
    continuousAt_read P i (p := fun z : D ↦ z.proj) hi hD.fst.continuousAt (hV l).continuousAt
  have hrW (l : Fin m) : ContinuousAt (fun z : D ↦ Q.read j z.proj (z.snd.2 l)) z₀ :=
    continuousAt_read Q j (p := fun z : D ↦ z.proj) hj hD.fst.continuousAt (hW l).continuousAt
  let T : Opens X := P.U i ⊓ Q.U j
  have hm (c : Fin m × Fin r × Fin s) : (Tensor.bundle P Q).data.IsSection T (fun y ↦
      P.write i y.val (Pi.single c.2.1 1) ⊗ₜ[ℂ] Q.write j y.val (Pi.single c.2.2 1)) := by
    have hp : P.IsSection T (fun y ↦ P.write i y.val (Pi.single c.2.1 1)) :=
      isSection_write_of_le P i inf_le_left _
    have hq : Q.IsSection T (fun y ↦ Q.write j y.val (Pi.single c.2.2 1)) :=
      isSection_write_of_le Q j inf_le_right _
    exact isSection_tensor P Q hp hq
  refine continuousAt_sum_sections (Tensor.bundle P Q).data (T := T) hm
    (p := fun z : D ↦ z.proj)
    (c := fun c z ↦ P.read i z.proj (z.snd.1 c.1) c.2.1 * Q.read j z.proj (z.snd.2 c.1) c.2.2)
    ⟨hi, hj⟩ hD.fst.continuousAt
    (fun c ↦ ((continuous_apply c.2.1).continuousAt.comp (hrV c.1)).mul
      ((continuous_apply c.2.2).continuousAt.comp (hrW c.1))) fun z hz ↦ ?_
  change ∑ l, z.snd.1 l ⊗ₜ[ℂ] z.snd.2 l = ∑ c : Fin m × Fin r × Fin s,
    (P.read i z.proj (z.snd.1 c.1) c.2.1 * Q.read j z.proj (z.snd.2 c.1) c.2.2) •
      (P.write i z.proj (Pi.single c.2.1 1) ⊗ₜ[ℂ] Q.write j z.proj (Pi.single c.2.2 1))
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun l _ ↦ tmul_eq_sum_write P Q i j hz.1 hz.2 _ _

variable [T2Space X] [CompactSpace X]

/-- The class of a holomorphic tensor product is the product of the classes. -/
theorem coefficient_class_tensor :
    coefficient_class (Tensor.bundle P Q).data = coefficient_class P * coefficient_class Q := by
  let := modelTopology (H r) V
  let := modelTopology (H s) W
  let := modelTopology (H (r * s)) (Tensor.bundle P Q).V
  let := coefficient_finite P
  let := coefficient_finite Q
  let := coefficient_finite (Tensor.bundle P Q).data
  let f : AtiyahSinger.ComplexBundle.Hom (fun x ↦ V x ⊗[ℂ] W x) (Tensor.bundle P Q).V :=
    ⟨fun _ ↦ LinearMap.id, continuous_tensor_id P Q⟩
  have h := kZeroClass_eq_of_iso (f.toIso fun _ ↦ Function.bijective_id)
  rw [kZeroClass_tensor] at h
  exact h.symm

end IndexInterop

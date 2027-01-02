module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import ANNS.ChapterIII.MixedWedgeSymbol
import ComplexGeometry.Analysis.Dolbeault.SymbolExact

/-! # The antiholomorphic exterior algebra -/

@[expose] public noncomputable section

open ANNS.ChapterIII ComplexTangent ExteriorAlgebra
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open scoped Classical TensorProduct ComplexConjugate

namespace ComplexGeometry.DolbeaultSymbol
variable {n q : ℕ}

abbrev Euclidean (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The antiholomorphic component of a Euclidean covector. -/
def antiLetter (n : ℕ) : Euclidean n →ₗ[ℂ] Letters n :=
  (letter .anti).comp (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).toLinearMap

/-- Projection from the antiholomorphic block. -/
def antiProjection (n : ℕ) : Letters n →ₗ[ℂ] Euclidean n :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap.comp
    (LinearMap.pi fun i : Fin n ↦ LinearMap.proj (Fin.natAdd n i))

@[simp] theorem antiProjection_antiLetter (v : Euclidean n) :
    antiProjection n (antiLetter n v) = v := by
  apply (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).injective
  ext i
  change Fin.append 0 ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) (Fin.natAdd n i) = _
  exact Fin.append_right _ _ _

/-- The induced map on exterior algebras. -/
def antiExterior (n : ℕ) : ExteriorAlgebra ℂ (Euclidean n) →ₐ[ℂ] Alg n :=
  ExteriorAlgebra.map (antiLetter n)

/-- The induced right-block projection is a left inverse. -/
theorem antiExterior_leftInverse (x : ExteriorAlgebra ℂ (Euclidean n)) :
    ExteriorAlgebra.map (antiProjection n) (antiExterior n x) = x := by
  have h : (antiProjection n).comp (antiLetter n) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact antiProjection_antiLetter v
  change ExteriorAlgebra.map (antiProjection n) (ExteriorAlgebra.map (antiLetter n) x) = x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h, ExteriorAlgebra.map_id]
  rfl

theorem antiExterior_injective (n : ℕ) : Function.Injective (antiExterior n) :=
  (show Function.LeftInverse (ExteriorAlgebra.map (antiProjection n)) (antiExterior n) from
    fun x ↦ antiExterior_leftInverse x).injective

/-- The restriction to homogeneous exterior degree. -/
def antiDegree (n q : ℕ) : (⋀[ℂ]^q (Euclidean n)) →ₗ[ℂ] Alg n :=
  (antiExterior n).toLinearMap.comp (⋀[ℂ]^q (Euclidean n)).subtype

theorem antiDegree_pure (u : Fin q → Euclidean n) :
    antiDegree n q (exteriorPower.ιMulti ℂ q u) =
      word .anti (fun i ↦ EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) (u i)) := by
  exact ExteriorAlgebra.map_apply_ιMulti _ _

/-- Each exterior degree maps to the corresponding antiholomorphic bidegree. -/
theorem antiDegree_type (v : ⋀[ℂ]^q (Euclidean n)) : ofType 0 q (antiDegree n q v) := by
  have hv : v ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q (M := Euclidean n))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  unfold ofType
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨u, rfl⟩ := h
    rw [antiDegree_pure]
    simpa only [word_zero, one_mul] using
      pure_mem (1 : ℂ) (0 : Fin 0 → H n)
        (fun i ↦ EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) (u i))
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, TensorProduct.tmul_add]; exact Submodule.add_mem _ hv hw
  | smul c v _ hv => rw [map_smul, TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c hv

/-- The image of each homogeneous degree is exactly its antiholomorphic type. -/
theorem antiDegree_range {w : Alg n} :
    w ∈ LinearMap.range (antiDegree n q) ↔ ofType 0 q w := by
  constructor
  · rintro ⟨v, rfl⟩
    exact antiDegree_type v
  · intro h
    let L := (TensorProduct.lid ℂ (Alg n)).toLinearMap
    have hs : forms ℂ n 0 q ≤ (LinearMap.range (antiDegree n q)).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, u, v, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, word_zero, one_mul]
      refine ⟨a • exteriorPower.ιMulti ℂ q (fun i ↦ (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (v i)), ?_⟩
      rw [map_smul, antiDegree_pure]
      have he : (fun i ↦ (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n))
          ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm (v i))) = v := by
        funext i
        exact (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).apply_symm_apply (v i)
      rw [he]
      simp [L]
    have t := hs h
    rw [Submodule.mem_comap] at t
    change TensorProduct.lid ℂ _ (1 ⊗ₜ[ℂ] w) ∈ _ at t
    rwa [TensorProduct.lid_tmul, one_smul] at t

/-- Exterior multiplication agrees with the antiholomorphic wedge symbol. -/
theorem antiExterior_wedge (v : Euclidean n) (x : ExteriorAlgebra ℂ (Euclidean n)) :
    antiExterior n (ι ℂ v * x) =
      symbolPlus .anti ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) (antiExterior n x) := by
  rw [plus_eq_mul, map_mul]
  simp [antiExterior, antiLetter, gen]

/-- Coordinate contractions commute with the antiholomorphic embedding. -/
theorem antiExterior_contract (i : Fin n) (x : ExteriorAlgebra ℂ (Euclidean n)) :
    antiExterior n (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Euclidean n)))
      ((LinearMap.proj i).comp (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).toLinearMap) x) =
    ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.insertAt (Fin.natAdd n i)
      (antiExterior n x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp [antiExterior, ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.insertAt,
      CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul]
    rw [show antiExterior n (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Euclidean n)) v) =
      ι ℂ (antiLetter n v) from ExteriorAlgebra.map_apply_ι _ _]
    conv_rhs => rw [map_mul, show antiExterior n (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Euclidean n)) v) =
      ι ℂ (antiLetter n v) from ExteriorAlgebra.map_apply_ι _ _]
    rw [ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.insert_mul, ← hx]
    congr 1
    congr 1
    change ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) i =
      Fin.append 0 ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) (Fin.natAdd n i)
    exact (Fin.append_right _ _ _).symm

/-- Hermitian contraction commutes with the antiholomorphic symbol. -/
theorem antiExterior_contract_inner (v : Euclidean n)
    (x : ExteriorAlgebra ℂ (Euclidean n)) :
    antiExterior n (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Euclidean n)))
      (innerₛₗ ℂ v) x) =
      symbolMinus .anti ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) (antiExterior n x) := by
  have hd : innerₛₗ ℂ v = ∑ i : Fin n, (starRingEnd ℂ) (v i) •
      ((LinearMap.proj i).comp (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).toLinearMap) := by
    ext w
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [hd]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    symbolMinus, slot, antiExterior_contract]
  rfl

end ComplexGeometry.DolbeaultSymbol

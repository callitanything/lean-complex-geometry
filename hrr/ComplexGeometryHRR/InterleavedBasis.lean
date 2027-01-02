module

public import ComplexGeometryHRR.RealToHolomorphic
public import AtiyahSinger.Topology.ComplexBundleRealOrientation
public import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

noncomputable section
namespace IndexInterop

open AtiyahSinger Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open scoped ContDiff Manifold

variable {n : ℕ}

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

/-- A real basis vector alternates between a complex basis vector and
its multiple by i. Reindexing only changes the type of the length. -/
theorem paired_basis (n : ℕ) :
    ((EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis.map
      (toComplex n).toLinearEquiv).reindex (finCongr (Nat.mul_comm n 2)) =
      complexBasisRealification (Pi.basisFun ℂ (Fin n)) := by
  let ρ : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  apply DFunLike.ext _ _
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := ρ.surjective k
  have hk : (finCongr (Nat.mul_comm n 2)).symm (ρ (i, j)) = Atlas.Paired.index i j :=
    Equiv.symm_apply_apply _ _
  rw [complexBasisRealification, Module.Basis.reindex_apply, hk, Module.Basis.map_apply,
    Module.Basis.reindex_apply]
  change toComplex n ((EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis (Atlas.Paired.index i j)) =
    (Complex.basisOneI.smulTower' (Pi.basisFun ℂ (Fin n))) (ρ.symm (ρ (i, j)))
  rw [ρ.symm_apply_apply, Module.Basis.smulTower'_apply, Pi.basisFun_apply]
  have haxis (a : Fin (n * 2)) : (EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis a = axis n a := by
    change EuclideanSpace.basisFun _ ℝ a = _
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [haxis, Complex.coe_basisOneI]
  fin_cases j
  · change toComplex n (axis n (Atlas.Paired.index i 0)) = (1 : ℂ) • OneOne.e i
    rw [one_smul, toComplex_axis_real]
  · exact toComplex_axis_imag i

variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure n)
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)

/-- The frame at the center is the frame in which the tangent chart
derivative is the identity. -/
theorem tangent_paired_basis (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    let L := VectorBundle.continuousLinearEquivAt ℝ W RT x
    (((EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis.map L.symm.toLinearEquiv).map (realToHolomorphic b x)).reindex
      (finCongr (Nat.mul_comm n 2)) = complexBasisRealification (Pi.basisFun ℂ (Fin n)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let L := VectorBundle.continuousLinearEquivAt ℝ W RT x
  have he (v : RT x) : L v = tangentSpaceCastModel 𝓘(ℝ, W) x v := by
    change tangentCoordChange 𝓘(ℝ, W) x x x v = v
    exact tangentCoordChange_self (by simp only [mfld_simps])
  rw [← paired_basis n]
  apply DFunLike.ext _ _
  intro k
  simp only [Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact congrArg (toComplex n) ((he (L.symm _)).symm.trans (L.apply_symm_apply _))

end IndexInterop

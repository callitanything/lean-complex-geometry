module

import ComplexGeometry.LineBundle.Chern.Operations
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Picard.Order

/-!
# The first Chern homomorphism on the Picard group
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

open ANNS.AlgebraicTopology

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

namespace PicardGroup

def chernClass (a : PicardGroup E M) : SingularCohomology M ℤ 2 :=
  Quotient.liftOn (s := LineCocycle.isoSetoid E M) a
    (fun A ↦ A.firstChern) (fun _ _ h ↦ h.elim fun e ↦ e.firstChern_eq)

theorem chernClass_picardClass : chernClass L.picardClass = L.firstChern :=
  L.centeredIso.firstChern_eq

/-- The target has multiplicative notation to match the tensor product on the source. -/
def firstChern (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M] :
    PicardGroup E M →* Multiplicative (SingularCohomology M ℤ 2) where
  toFun a := Multiplicative.ofAdd (chernClass a)
  map_one' := by
    rw [← LineCocycle.picardClass_trivial E M,chernClass_picardClass,LineCocycle.firstChern_trivial]
    rfl
  map_mul' a b := by
    obtain ⟨A,rfl⟩ := exists_presentation a
    obtain ⟨B,rfl⟩ := exists_presentation b
    rw [← A.picardClass_tensor B,chernClass_picardClass,chernClass_picardClass,
      chernClass_picardClass,LineCocycle.firstChern_tensor]
    rfl

theorem firstChern_picardClass :
    firstChern E M L.picardClass = Multiplicative.ofAdd L.firstChern :=
  congrArg Multiplicative.ofAdd (chernClass_picardClass L)

end PicardGroup

namespace LineCocycle

theorem firstChern_power (n : ℤ) : (L.power n).firstChern = n • L.firstChern := by
  apply Multiplicative.ofAdd.injective
  rw [← PicardGroup.firstChern_picardClass,picardClass_power,map_zpow,
    PicardGroup.firstChern_picardClass]
  rfl

theorem firstChern_homLine : (L.homLine K).firstChern = K.firstChern - L.firstChern := by
  change ((L.power (-1)).tensor K).firstChern = _
  rw [firstChern_tensor,firstChern_power,neg_one_zsmul,add_comm,sub_eq_add_neg]

theorem IsTorsion.firstChern_mem_torsion {L : LineCocycle E M ι} (h : L.IsTorsion) :
    L.firstChern ∈ Submodule.torsion ℤ (SingularCohomology M ℤ 2) := by
  obtain ⟨n,hn,ht⟩ := h
  exact ⟨⟨(n : ℤ),mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩,by
    change (n : ℤ) • L.firstChern = 0
    rw [← firstChern_power,firstChern_eq_zero_iff]
    exact ht.isContinuouslyTrivial⟩

end LineCocycle

end ComplexGeometry

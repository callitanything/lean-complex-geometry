module

import ComplexGeometry.Surface.Inoue.Group.Action
import ComplexGeometry.Surface.Kodaira.Shear.ShearCompact
import ComplexGeometry.Surface.Inoue.Upper.Betti
public import ComplexGeometry.Surface.Inoue.Group.Conjugation
public import ComplexGeometry.Surface.Inoue.Upper.Quotient

/-!
# Compact Inoue surfaces with positive and negative determinant
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InoueNMatrix

open UpperAffine

variable (d : InoueNMatrix)

theorem step_mem : d.step ∈ volumeGroup 2 := by
  change ‖(d.a : ℂ) * d.N.det‖ ^ 2 = d.a ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d.pos]
  rcases d.det with h|h <;> simp [h]

def extension : UpperExtension where
  level := d.lattice.group
  step := d.step
  unit := d.lattice.le_ker
  period := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp d.u_ne
    exact ⟨_, (d.lattice.generator i).property, by rw [d.generator_eq]; exact hi⟩
  expands := d.expands
  centered := rfl
  normalizes := d.normalizes
  weight := ⟨2, by decide, d.step_mem⟩

def generators : Set UpperAffine :=
  insert d.step (insert (shift 0 0 d.D) (range fun i ↦ shift (d.u i) (d.v i) (d.c i)))

theorem group_eq : d.extension.group = Subgroup.closure d.generators := by
  have hstep : d.step ∈ Subgroup.closure d.generators := Subgroup.subset_closure (Or.inl rfl)
  have hc : d.lattice.center.val ∈ Subgroup.closure d.generators :=
    Subgroup.subset_closure (Or.inr (Or.inl d.center_eq))
  have hg (i : Fin 2) : (d.lattice.generator i).val ∈ Subgroup.closure d.generators :=
    Subgroup.subset_closure (Or.inr (Or.inr ⟨i, (d.generator_eq i).symm⟩))
  apply le_antisymm
  · apply sup_le _ (Subgroup.zpowers_le.mpr hstep)
    intro g h
    obtain ⟨l, k, he⟩ := d.lattice.exists_period ⟨g, h⟩
    have he' : (d.lattice.period l k).val = g := congrArg Subtype.val he
    rw [← he', d.lattice.normal_form]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (hg 0) _)
      (Subgroup.zpow_mem _ (hg 1) _)) (Subgroup.zpow_mem _ hc _)
  apply (Subgroup.closure_le _).mpr
  rintro g (rfl|rfl|⟨i, rfl⟩)
  · exact d.extension.step_mem
  · rw [← d.center_eq]
    exact d.extension.le_group d.lattice.center.property
  change shift (d.u i) (d.v i) (d.c i) ∈ d.extension.group
  rw [← d.generator_eq]
  exact d.extension.le_group (d.lattice.generator i).property

instance free : IsCancelSMul d.extension.level InouePlane := d.lattice.free

instance proper : ProperlyDiscontinuousSMul d.extension.level InouePlane := d.lattice.proper

abbrev Surface := d.extension.Surface

abbrev proj : InouePlane → d.Surface := d.extension.proj

instance compact : CompactSpace d.Surface := d.lattice.compact d.extension rfl

theorem surface : IsCompactComplexSurface (ℂ × ℂ) d.Surface := d.extension.surface

theorem cover : HasExpandingCover (ℂ × ℂ) d.Surface := d.extension.hasExpandingCover

theorem quotient : IsQuotientCoveringMap d.proj (Subgroup.closure d.generators) := by
  rw [← d.group_eq]
  exact d.extension.quotient

theorem rank_one (K : Subgroup d.extension.group) (hK : K.FiniteIndex) :
    Cardinal.toENat (Module.rank ℝ (RealCharacters K)) = 1 := by
  apply d.extension.rank_one d.lattice.displacement d.lattice.displacement_surjective
    d.lattice.powers_in_commutator d.action d.action_free _ K
  intro x
  obtain ⟨l, k, rfl⟩ := d.lattice.exists_period x
  refine ⟨d.transform l k, ?_, ?_⟩
  · change d.lattice.index (d.transform l k) = d.action (d.lattice.index (d.lattice.period l k))
    rw [d.transform_index, d.lattice.index_period]
  exact mul_inv_eq_iff_eq_mul.mp (d.conj_period l k)

theorem firstBettiNumber_eq_one : firstBettiNumber d.Surface = 1 :=
  d.extension.firstBettiNumber_eq_one d.extension.quotient d.rank_one

theorem firstBettiNumber_cover {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {π : X → d.Surface} (hc : IsCoveringMap π) (hf : ∀ y, Finite {x // π x = y}) :
    firstBettiNumber X = 1 :=
  d.extension.firstBettiNumber_cover d.extension.quotient d.rank_one hc hf

theorem isClassVII : IsClassVII (ℂ × ℂ) d.Surface :=
  ⟨d.surface, d.cover.kodairaDimension_eq_bot d.surface.dimension, d.firstBettiNumber_eq_one⟩

end ComplexGeometry.InoueNMatrix

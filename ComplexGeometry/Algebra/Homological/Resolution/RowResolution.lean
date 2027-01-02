module

public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveSplitRow
public import ComplexGeometry.Algebra.Homological.Resolution.ExactInjectiveRows
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveColumns

/-!
# Lifting a morphism of short exact sequences to the three resolutions at once
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact) (φ : S ⟶ T)

open HomologicalComplex

def rowAugmentation : (CochainComplex.single₀ (ShortComplex C)).obj S ⟶ complex h :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨inclusion h,by
    rw [complex_d]
    exact inclusion_differential h 0⟩

theorem rowAugmentation_f_zero : (rowAugmentation h).f 0 = inclusion h :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem rowAugmentation_quasiIso : QuasiIso (rowAugmentation h) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · simp only [shortComplexFunctor',rowAugmentation_f_zero,complex_d]
        exact exact_inclusion h 0
      · simp only [shortComplexFunctor',rowAugmentation_f_zero]
        exact mono_inclusion h
    · rfl
    · rfl
    · exact (complex h).shape 0 0 (by simp)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
      simp only [sc',shortComplexFunctor',complex_d]
      exact exact_differential h n
    · exact CochainComplex.exactAt_succ_single_obj _ _

/-- The same horseshoe, resolved in the abelian category of short complexes. -/
def rowResolution : InjectiveResolution S where
  cocomplex := complex h
  injective n := injective_splitRow (syzygies h n).val
  ι := rowAugmentation h
  quasiIso := rowAugmentation_quasiIso h

def rowLift : complex h ⟶ complex k :=
  InjectiveResolution.desc φ (rowResolution k) (rowResolution h)

theorem rowLift_zero :
    inclusion h ≫ (rowLift h k φ).f 0 = φ ≫ inclusion k := by
  rw [← rowAugmentation_f_zero,← rowAugmentation_f_zero]
  exact InjectiveResolution.desc_commutes_zero φ (rowResolution k) (rowResolution h)

end InjectiveHorseshoe

end ComplexGeometry

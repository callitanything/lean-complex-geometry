module

public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair

/-!
# A period pair for any full lattice in the complex plane
-/

@[expose] public noncomputable section

open Function Filter Set Metric Module
open scoped Topology

namespace ComplexGeometry



theorem exists_periodPair (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ P : PeriodPair, P.lattice = Λ := by
  let : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let b := Module.finBasisOfFinrankEq ℤ Λ
    (show Module.finrank ℤ Λ = 2 by rw [ZLattice.rank ℝ Λ, Complex.finrank_real_complex])
  let a := b.ofZLatticeBasis ℝ
  have he : ![a 0,a 1] = ⇑a := by
    funext i
    fin_cases i <;> rfl
  let P : PeriodPair := ⟨a 0,a 1,he.symm ▸ a.linearIndependent⟩
  have hP : ⇑P.basis = ⇑a := by
    funext i
    fin_cases i
    · exact P.basis_zero
    · exact P.basis_one
  refine ⟨P,?_⟩
  rw [P.lattice_eq_span_range_basis,hP]
  exact b.ofZLatticeBasis_span ℝ

/-- The real linear map evaluating the two coefficients. -/
def periodMap (u v : ℂ) : (ℝ × ℝ) →ₗ[ℝ] ℂ where
  toFun z := z.1 • u + z.2 • v
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a x := by simp [mul_smul,smul_add]

theorem periodMap_apply (u v : ℂ) (z : ℝ × ℝ) :
    periodMap u v z = z.1 • u + z.2 • v := rfl

theorem injective_periodMap {u v : ℂ} (h : LinearIndependent ℝ ![u,v]) :
    Injective (periodMap u v) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b⟩ he
  obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp h a b he
  exact Prod.ext ha hb

theorem surjective_periodMap {u v : ℂ} (h : LinearIndependent ℝ ![u,v]) :
    Surjective (periodMap u v) := by
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).mp (injective_periodMap h)

end ComplexGeometry

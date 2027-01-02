module

public import ComplexGeometry.Surface.Inoue.Examples.SpectralData
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.ZMod.Basic
public import ComplexGeometry.Algebra.Lattice.Shear.ShearRelations
public import ComplexGeometry.Surface.Inoue.TypeN.Quotient
import ComplexGeometry.Algebra.AbelianGroup.TorsionExponent
import ComplexGeometry.Surface.Inoue.TypeN.Homology

/-!
# A cyclic group of order four in the negative family
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InoueNMatrix

def negativeCentralExample := negativeExample ![0, 1] 2 (by decide)

theorem negative_coinvariants :
    Nonempty (negativeCentralExample.Coinvariants ≃+ ZMod 4) := by
  let d := negativeCentralExample
  let f : Coordinates →ₗ[ℤ] ZMod 4 :=
    (AddMonoidHom.mk' (fun x : Coordinates ↦ ((x.1 0 + 2 * x.2 : ℤ) : ZMod 4)) (by
      intro x y
      simp [mul_add]
      abel)).toIntLinearMap
  have hf : Surjective f := by
    intro u
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective u
    exact ⟨(![m, 0], 0), by simp [f]⟩
  have h₀ : d.N 0 - ShearLattice.axis 0 1 = ![0, 1] := by
    funext i
    fin_cases i <;> norm_num [d, negativeCentralExample, negativeExample, ShearLattice.axis]
  have h₁ : d.N 1 - ShearLattice.axis 1 1 = ![2, 0] := by
    funext i
    fin_cases i <;> norm_num [d, negativeCentralExample, negativeExample, ShearLattice.axis]
  have hp : d.p = ![0, 1] := rfl
  have hr : d.r = 2 := rfl
  have hd : d.N.det = -1 := by
    norm_num [d, negativeCentralExample, negativeExample, Matrix.det_fin_two]
  have hk : d.relations = LinearMap.ker f := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x (rfl|rfl|⟨i, rfl⟩)
      · change f (0, d.r) = 0
        rw [hr]
        simp [f]
        decide
      · change f (0, d.N.det - 1) = 0
        rw [hd]
        simp [f]
        decide
      change f (d.N i - ShearLattice.axis i 1, d.p i) = 0
      fin_cases i <;> simp [h₀, h₁, hp, f]
      decide
    have hrow (i : Fin 2) : (d.N i - ShearLattice.axis i 1, d.p i) ∈ d.relations :=
      Submodule.subset_span (Or.inr (Or.inr ⟨i, rfl⟩))
    have ha := hrow 0
    have hb := hrow 1
    rw [h₀, hp] at ha
    rw [h₁, hp] at hb
    have hc : ((0, 2) : Coordinates) ∈ d.relations :=
      Submodule.subset_span (Or.inl rfl)
    rintro ⟨l, k⟩ hx
    have he : ((l 0 + 2 * k : ℤ) : ZMod 4) = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    norm_num at hn
    convert d.relations.add_mem (d.relations.add_mem (d.relations.smul_mem (l 1) ha)
      (d.relations.smul_mem (2 * n - k) hb)) (d.relations.smul_mem (k - n) hc) using 1
    apply Prod.ext
    · funext i
      fin_cases i <;> simp
      omega
    simp
    omega
  change Nonempty ((Coordinates ⧸ d.relations) ≃+ ZMod 4)
  rw [hk]
  exact ⟨(f.quotKerEquivOfSurjective hf).toAddEquiv⟩

theorem negative_firstHomology :
    Nonempty (FirstHomology negativeCentralExample.Surface ≃+ ℤ × ZMod 4) := by
  obtain ⟨e⟩ := negativeCentralExample.firstHomology
  obtain ⟨f⟩ := negative_coinvariants
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr f)⟩

theorem negative_not_split :
    IsEmpty (FirstHomology negativeCentralExample.Surface ≃+ ℤ × ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := negative_firstHomology
  exact no_equiv_of_torsion_exponent e (n := 2) (x := 1) (by decide) (by decide)

end ComplexGeometry.InoueNMatrix

module

public import ComplexGeometry.Surface.Inoue.Examples.SpectralData
import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomologyEquiv
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.ZMod.Basic
public import ComplexGeometry.Algebra.Lattice.Shear.ShearRelations
public import ComplexGeometry.Surface.Inoue.TypeN.Quotient
import ComplexGeometry.Algebra.AbelianGroup.TorsionExponent
import ComplexGeometry.Surface.Inoue.TypeN.Homology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Central offsets can change the integral homology

Consider the positive family with matrix of rows (3,2) and (4,3), twist
two and offsets (h,0). The elementary divisors of the matrix minus the
identity are both two. The torsion exponent changes when h goes from
zero to one.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InoueNMatrix

def centralExample (h : ℤ) (t : ℂ) := positiveExample ![h, 0] 2 (by decide) t

variable (t : ℂ)

theorem central_relations (h : ℤ) :
    (centralExample h t).relations =
      Submodule.span ℤ {(![2, 2], h), (![4, 2], 0), (0, 2)} := by
  have hs :
      (range (fun i ↦ ((centralExample h t).N i - ShearLattice.axis i 1,
        (centralExample h t).p i))) = {(![2, 2], h), (![4, 2], 0)} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h₀ : (centralExample h t).N 0 - ShearLattice.axis 0 1 = ![2, 2] := by
      funext i
      fin_cases i <;> norm_num [centralExample, positiveExample, ShearLattice.axis]
    have h₁ : (centralExample h t).N 1 - ShearLattice.axis 1 1 = ![4, 2] := by
      funext i
      fin_cases i <;> norm_num [centralExample, positiveExample, ShearLattice.axis]
    simp only [h₀, h₁, eq_comm]
    rfl
  have hd : (centralExample h t).N.det = 1 := by
    norm_num [centralExample, positiveExample, Matrix.det_fin_two]
  rw [relations, hs, hd, sub_self, show (centralExample h t).r = 2 from rfl]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro x (rfl|rfl|rfl|rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  rintro x (rfl|rfl|rfl) <;> exact Submodule.subset_span (by simp)

private theorem in_relations (h a b c : ℤ) :
    a • ((![2, 2], h) : Coordinates) + b • ((![4, 2], 0) : Coordinates) +
      c • ((0, 2) : Coordinates) ∈ (centralExample h t).relations := by
  rw [central_relations]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem coinvariants_one :
    Nonempty ((centralExample 1 t).Coinvariants ≃+ ZMod 4 × ZMod 2) := by
  let f : Coordinates →ₗ[ℤ] ZMod 4 × ZMod 2 :=
    (AddMonoidHom.mk' (fun x : Coordinates ↦
      (((x.1 0 + 2 * x.2 : ℤ) : ZMod 4), (x.1 1 : ZMod 2))) (by
        intro x y
        simp [mul_add]
        abel)).toIntLinearMap
  have hf : Surjective f := by
    rintro ⟨u, v⟩
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective v
    exact ⟨(![m, n], 0), by simp [f]⟩
  have hk : (centralExample 1 t).relations = LinearMap.ker f := by
    apply le_antisymm
    · rw [central_relations]
      apply Submodule.span_le.mpr
      rintro x (rfl|rfl|rfl) <;> change f _ = 0 <;> simp [f] <;> decide
    rintro ⟨l, k⟩ hx
    have h₀ : ((l 0 + 2 * k : ℤ) : ZMod 4) = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have h₁ : (l 1 : ZMod 2) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    norm_num at hn hm
    convert in_relations t 1 (2 * m - 2 * n + k) (2 * n - k - m) (n - m) using 1
    apply Prod.ext
    · funext i
      fin_cases i <;> simp <;> omega
    simp
    omega
  unfold Coinvariants
  rw [hk]
  exact ⟨(f.quotKerEquivOfSurjective hf).toAddEquiv⟩

theorem coinvariants_zero :
    Nonempty ((centralExample 0 t).Coinvariants ≃+ ZMod 2 × ZMod 2 × ZMod 2) := by
  let f : Coordinates →ₗ[ℤ] ZMod 2 × ZMod 2 × ZMod 2 :=
    (AddMonoidHom.mk' (fun x : Coordinates ↦
      ((x.1 0 : ZMod 2), (x.1 1 : ZMod 2), (x.2 : ZMod 2))) (by
        intro x y
        simp)).toIntLinearMap
  have hf : Surjective f := by
    rintro ⟨u, v, w⟩
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective v
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective w
    exact ⟨(![m, n], k), rfl⟩
  have hk : (centralExample 0 t).relations = LinearMap.ker f := by
    apply le_antisymm
    · rw [central_relations]
      apply Submodule.span_le.mpr
      rintro x (rfl|rfl|rfl) <;> change f _ = 0 <;> simp [f] <;> decide
    rintro ⟨l, k⟩ hx
    have h₀ : (l 0 : ZMod 2) = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have he := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    have h₁ : (l 1 : ZMod 2) = 0 := congrArg Prod.fst he
    have h₂ : (k : ZMod 2) = 0 := congrArg Prod.snd he
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
    norm_num at hn hm hc
    convert in_relations t 0 (2 * m - n) (n - m) c using 1
    apply Prod.ext
    · funext i
      fin_cases i <;> simp <;> omega
    simp
    omega
  unfold Coinvariants
  rw [hk]
  exact ⟨(f.quotKerEquivOfSurjective hf).toAddEquiv⟩

theorem firstHomology_one :
    Nonempty (FirstHomology (centralExample 1 t).Surface ≃+ ℤ × ZMod 4 × ZMod 2) := by
  obtain ⟨e⟩ := (centralExample 1 t).firstHomology
  obtain ⟨f⟩ := coinvariants_one t
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr f)⟩

theorem firstHomology_zero :
    Nonempty (FirstHomology (centralExample 0 t).Surface ≃+ ℤ × ZMod 2 × ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := (centralExample 0 t).firstHomology
  obtain ⟨f⟩ := coinvariants_zero t
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr f)⟩

theorem not_split_one :
    IsEmpty (FirstHomology (centralExample 1 t).Surface ≃+ ℤ × ZMod 2 × ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := firstHomology_one t
  exact no_equiv_of_torsion_exponent e (n := 2) (x := (1, 0)) (by decide) (by decide)

theorem central_not_homotopy_equivalent (u : ℂ) :
    IsEmpty (ContinuousMap.HomotopyEquiv (centralExample 1 t).Surface
      (centralExample 0 u).Surface) := by
  obtain ⟨e⟩ := firstHomology_zero u
  exact ⟨fun h ↦ (not_split_one t).false
    ((FirstHomology.homotopyEquiv h ((centralExample 1 t).proj InouePlane.base)).trans e)⟩

end ComplexGeometry.InoueNMatrix

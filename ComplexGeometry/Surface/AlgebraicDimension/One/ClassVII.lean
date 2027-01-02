module

import ComplexGeometry.Surface.AlgebraicDimension.One.MinimalFibration
import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusCases
import ComplexGeometry.Surface.Elliptic.Equality.SmoothFiberEquality
import ComplexGeometry.Surface.MinimalModel.MinimalSurface
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.Elliptic.KodairaDimension.RationalCases
import ComplexGeometry.Surface.Elliptic.KodairaDimension.OrbifoldNegative
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero

/-! # Elliptic fibrations of class VII surfaces -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

omit [CompactSpace B] [ConnectedSpace B] [Nontrivial B] in
/-- A relatively minimal elliptic fibration on a class VII surface has
base genus zero and all reduced fibers smooth. -/
theorem IsClassVII.elliptic_base_and_smooth_fibers (hVII : IsClassVII E X)
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    curveGenus B = 0 ∧ ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}) := by
  constructor
  · by_contra hn
    have hg : 0 < curveGenus B := Nat.pos_of_ne_zero hn
    rcases f.positive_genus_cases hm hg with h | ⟨h, _⟩
    · rw [hVII.2.1] at h
      simp at h
    · rw [hVII.2.1] at h
      simp at h
  · exact f.isSmoothHypersurface_of_euler_eq_zero hm hVII.irregularity_and_euler.2.2

/-- The multiplicities of the multiple fibers form a spherical list. -/
theorem IsClassVII.elliptic_multipleFiber_cases (hVII : IsClassVII E X)
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    let ms := multipleFiberList f.holomorphic f.surjective
    ms.length ≤ 2 ∨ (∃ k, 2 ≤ k ∧ ms.Perm [2,2,k]) ∨
      ms.Perm [2,3,3] ∨ ms.Perm [2,3,4] ∨ ms.Perm [2,3,5] := by
  let ms := multipleFiberList f.holomorphic f.surjective
  have hbase : curveGenus B = 0 := (hVII.elliptic_base_and_smooth_fibers f hm).1
  have hχ : structureEulerChar E X = 0 := hVII.irregularity_and_euler.2.2
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  have hP : plurigenus E X 12 = 0 := (kodairaDimension_eq_bot_iff E X).mp hVII.2.1 12 (by decide)
  rw [plurigenus_eq_roundedOrbifoldDegree_of_elliptic f.holomorphic e c hd hc hg hm
    f.surjective hbase (by omega)] at hP
  rw [hχ] at hP
  have hneg : roundedOrbifoldDegree 0 ms 12 < 0 := by
    dsimp only [ms] at *
    simp only [Int.toNat_zero] at hP
    omega
  have hmultip : ∀ m ∈ ms, 2 ≤ m := two_le_of_mem_multipleFiberList f.holomorphic f.surjective
  have hdeg : orbifoldDegree 0 ms < 0 := (roundedOrbifoldDegree_twelve_neg_iff hmultip).mp hneg
  exact orbifoldDegree_zero_negative_cases hmultip hdeg

/-- In algebraic dimension one the fibration has a rational base, smooth
reduced fibers, and a spherical multiple-fiber list. -/
theorem IsClassVII.exists_elliptic_fibration_with_multiplicities
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 1) (hb : bettiNumber X 2 = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ) ∞ C)
      (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C) (_ : Nontrivial C)
      (p : X → C) (f : IsEllipticFibration E p), IsRelativelyMinimal E p ∧
      curveGenus C = 0 ∧ (∀ c, IsSmoothHypersurface ℂ E (p ⁻¹' {c})) ∧
      let ms := multipleFiberList f.holomorphic f.surjective
      ms.length ≤ 2 ∨ (∃ k, 2 ≤ k ∧ ms.Perm [2,2,k]) ∨
        ms.Perm [2,3,3] ∨ ms.Perm [2,3,4] ∨ ms.Perm [2,3,5] := by
  have hm := isMinimalSurface_of_bettiNumber_eq_zero hVII.1.dimension hb
  obtain ⟨C,_,_,_,_,_,_,_,p,f,hrel,_⟩ := hm.exists_elliptic_formula_of_algebraicDimension_one ha
  have hg := hVII.elliptic_base_and_smooth_fibers f hrel
  exact ⟨C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,p,f,hrel,hg.1,hg.2,hVII.elliptic_multipleFiber_cases f hrel⟩

/-- In algebraic dimension one the construction of the fibration requires no section. -/
theorem IsClassVII.exists_elliptic_smooth_fibers (hVII : IsClassVII E X)
    (ha : algebraicDimension E X = 1) (hb : bettiNumber X 2 = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ) ∞ C)
      (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C) (_ : Nontrivial C)
      (p : X → C) (_ : IsEllipticFibration E p), IsRelativelyMinimal E p ∧
        curveGenus C = 0 ∧ ∀ c, IsSmoothHypersurface ℂ E (p ⁻¹' {c}) := by
  obtain ⟨C,_,_,_,_,_,_,_,p,f,hrel,hg,hs,_⟩ :=
    hVII.exists_elliptic_fibration_with_multiplicities ha hb
  exact ⟨C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,p,f,hrel,hg,hs⟩

end ComplexGeometry

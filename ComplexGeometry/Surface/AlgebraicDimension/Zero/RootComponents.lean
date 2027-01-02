module

import ComplexGeometry.LineBundle.Root.Cover.FrameImage
public import ComplexGeometry.Curve.Normalization.Basic
import ComplexGeometry.AnalyticSet.Component.IrreducibleCover
import ComplexGeometry.AnalyticSet.Component.IrreducibleImage
import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfacePullback
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Surface.Intersection.Curve.ZeroBettiSingular
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Root.RootCover

/-!
# Components of a lifted normalization in a cyclic root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type*} {T : LineCocycle E X ι} {n : ℕ} {s : (T.power n).sections}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {S : Set X} {ν : B → X} (hν : IsCurveNormalization E S ν)
  {u : B → T.Root s hn hs} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ u)
  (he : base ∘ u = ν) (b : B) (hb : IsHolomorphicSliceAt ℂ ℂ E S (ν b))

include hν hu he hb in
/-- The translates of a lift of a normalization are exactly the analytic
components of the inverse image of the curve. -/
theorem analyticComponents_preimage_eq_lift_translates :
    analyticComponents E (base ⁻¹' S) =
      range (fun ζ : rootsOfUnity n ℂ ↦ range (fun x : B ↦ ζ • u x)) := by
  let : NeZero n := ⟨hn.ne'⟩
  let A : rootsOfUnity n ℂ → Set (T.Root s hn hs) :=
    fun ζ ↦ range (fun x : B ↦ ζ • u x)
  have hA (ζ : rootsOfUnity n ℂ) : IsIrreducibleAnalyticSubset E (A ζ) := by
    have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (fun x : B ↦ ζ • u x) :=
      (isLocalDiffeomorph_smul (s := s) (hn := hn) (hs := hs) ζ).contMDiff.comp hu
    exact isIrreducibleAnalyticSubset_range hg hg.continuous.isProperMap
  have hsep (ζ η : rootsOfUnity n ℂ) (h : A ζ ⊆ A η) : ζ = η := by
    have hz : ζ • u b ∈ A η := h (mem_range_self b)
    obtain ⟨c,hc⟩ := hz
    have hbase : ν c = ν b := by
      have h := congrArg base hc
      simpa only [base_smul, show ∀ z, (u z).base = ν z from fun z ↦ congrFun he z] using h
    have hcb : c = b := hν.unique b hb c hbase
    subst c
    exact smul_injective (u b) hc.symm
  have hcover : (⋃ ζ, A ζ) = base ⁻¹' S := by
    ext r
    constructor
    · intro hr
      obtain ⟨ζ,c,rfl⟩ := mem_iUnion.mp hr
      change (ζ • u c).base ∈ S
      rw [base_smul, show (u c).base = ν c from congrFun he c]
      exact hν.mem c
    · intro hr
      obtain ⟨c,hc⟩ := hν.exists_point hr
      have hbase : (u c).base = r.base := by
        change (base ∘ u) c = r.base
        rw [he,hc]
      obtain ⟨ζ,hζ,_⟩ := existsUnique_smul hbase
      exact mem_iUnion.mpr ⟨ζ,c,hζ⟩
  exact analyticComponents_eq_range hA hsep hcover

variable [CompactSpace X] [ConnectedSpace (T.Root s hn hs)]

include hν hu he hb in
/-- If the second Betti number of the root cover vanishes, distinct
translates of the lifted normalization are disjoint, and the projection is
injective on its image. -/
theorem injOn_base_range_of_bettiNumber_eq_zero
    (d : finrank ℂ E = 2) (hS : IsAnalyticHypersurface E S)
    (hbetti : bettiNumber (T.Root s hn hs) 2 = 0) :
    InjOn base (range u) := by
  let : NeZero n := ⟨hn.ne'⟩
  let A : rootsOfUnity n ℂ → Set (T.Root s hn hs) :=
    fun ζ ↦ range (fun x : B ↦ ζ • u x)
  have hcomponents : analyticComponents E (base ⁻¹' S) = range A :=
    analyticComponents_preimage_eq_lift_translates hν hu he b hb
  have hcomp (ζ : rootsOfUnity n ℂ) : A ζ ∈ analyticComponents E (base ⁻¹' S) := by
    rw [hcomponents]
    exact ⟨ζ,rfl⟩
  have hroot : IsAnalyticHypersurface E ((base (s := s) (hn := hn) (hs := hs)) ⁻¹' S) :=
    hS.preimage_of_localDiffeomorph (isLocalDiffeomorph_base (s := s) (hn := hn) (hs := hs))
  have hA (ζ : rootsOfUnity n ℂ) : IsAnalyticHypersurface E (A ζ) :=
    hroot.component (hcomp ζ)
  have hI (ζ : rootsOfUnity n ℂ) : IsIrreducibleAnalyticSubset E (A ζ) :=
    (hcomp ζ).1.1
  have hdisjoint (ζ : rootsOfUnity n ℂ) : A 1 = A ζ ∨ Disjoint (A 1) (A ζ) := by
    by_cases hz : A 1 = A ζ
    · exact .inl hz
    · exact .inr ((hA 1).disjoint_of_irreducible_bettiNumber_eq_zero d hbetti
        (hA ζ) (hI 1) (hI ζ) hz)
  have hone (ζ : rootsOfUnity n ℂ) (hz : A 1 = A ζ) : ζ = 1 := by
    have hzmem : ζ • u b ∈ A 1 := by
      rw [hz]
      exact ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := hzmem
    have hbase : ν c = ν b := by
      have h := congrArg base hc
      simpa only [one_smul, base_smul, show ∀ z, (u z).base = ν z from fun z ↦ congrFun he z] using h
    have hcb : c = b := hν.unique b hb c hbase
    subst c
    apply smul_injective (u b)
    simpa only [one_smul] using hc.symm
  intro r hr t ht hrt
  obtain ⟨c,rfl⟩ := hr
  obtain ⟨z,rfl⟩ := ht
  obtain ⟨ζ,hζ,_⟩ := existsUnique_smul hrt
  have hleft : u z ∈ A 1 := ⟨z,one_smul _ _⟩
  have hright : u z ∈ A ζ := ⟨c,hζ⟩
  rcases hdisjoint ζ with hz | hz
  · have hz' := hone ζ hz
    simpa only [hz',one_smul] using hζ
  · exact (Set.disjoint_left.mp hz hleft hright).elim

end ComplexGeometry.LineCocycle.Root

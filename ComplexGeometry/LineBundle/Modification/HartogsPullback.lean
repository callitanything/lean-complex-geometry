module

import ComplexGeometry.Manifold.Extension.HartogsDescent
public import ComplexGeometry.LineBundle.Pullback.PullbackOpen
public import ComplexGeometry.Manifold.Extension.Hartogs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Descent of line bundle sections across a modification in codimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  {S : Set Y} {p : X → Y} {σ : Y → X}
  (hc : HasCodimTwoCharts F S) (hS : IsClosed S)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (hi : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ σ Sᶜ)
  (hr : ∀ y ∈ Sᶜ, p (σ y) = y) (hd : Dense (σ '' Sᶜ))

namespace LineCocycle

variable {ι : Type*} (L : LineCocycle F Y ι) (hs : Surjective p)

include hc hS hp hi hr hd hs in
theorem bijective_pullbackOn_of_codimTwo (U : Opens Y) : Bijective (L.pullbackOn hp U) := by
  classical
  obtain ⟨s,hs⟩ := hs.hasRightInverse
  constructor
  · intro a b hab
    apply Subtype.ext
    funext y
    let z : fiberTube hp.continuous U := ⟨s y, by
      change p (s y) ∈ U
      rw [hs y]
      exact y.property⟩
    have hz : tubeProjection hp.continuous U z = y := Subtype.ext (hs _)
    simpa only [pullbackOn_apply,hz] using congrFun (congrArg Subtype.val hab) z
  · intro t
    let f : X → ℂ := Function.extend (Subtype.val : fiberTube hp.continuous U → X) t.val (fun _ ↦ 0)
    have hft : f ∘ (Subtype.val : fiberTube hp.continuous U → X) = t.val :=
      funext (Subtype.val_injective.extend_apply t.val (fun _ ↦ 0))
    have hf := (mem_sectionsOn_iff_coeff (L.pullback hp)).mp (hft ▸ t.property)
    have hconst (x : X) (hx : p x ∈ U) : f (s (p x)) = f x := by
      let i := L.indexAt (p x)
      obtain ⟨g,_,hg⟩ := hc.exists_descend hS hp hi hr hd
        (U.isOpen.inter (L.domain i).isOpen) (hf i)
      have he (u : X) (hu : p u = p x) : g (p x) = f u := by
        have h : p u ∈ (U : Set Y) ∩ L.domain i := hu.symm ▸
          (show p x ∈ (U : Set Y) ∩ L.domain i from ⟨hx,L.mem_domain _⟩)
        have hi' : (L.pullback hp).indexAt u = i := congrArg L.indexAt hu
        calc
          _ = g (p u) := congrArg g hu.symm
          _ = (L.pullback hp).coeff f i u := hg h
          _ = f u := by rw [← hi',(L.pullback hp).coeff_indexAt]
      exact (he _ (hs _)).symm.trans (he _ rfl)
    have ht : (f ∘ s) ∘ (Subtype.val : U → Y) ∈ L.sectionsOn U := by
      apply L.mem_sectionsOn_iff_coeff.mpr
      intro i
      obtain ⟨g,hg,he⟩ := hc.exists_descend hS hp hi hr hd
        (U.isOpen.inter (L.domain i).isOpen) (hf i)
      apply hg.congr
      intro y hy
      have hh : p (s y) ∈ (U : Set Y) ∩ L.domain i := by rwa [hs]
      have ha : g (p (s y)) = (L.pullback hp).coeff f i (s y) := he hh
      simp only [coeff,pullback,Function.comp_apply,hs y] at ha
      exact ha.symm
    refine ⟨⟨_,ht⟩,?_⟩
    apply Subtype.ext
    funext z
    exact (hconst z.val z.property).trans (congrFun hft z)

end LineCocycle

end ComplexGeometry

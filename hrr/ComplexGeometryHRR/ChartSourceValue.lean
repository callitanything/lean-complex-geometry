module

public import ComplexGeometryHRR.SurfaceLocalMaps
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
public import AtiyahSinger.Topology.LocalHomologyChart
public import TauCeti.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-! Image in the model of a local homology class represented on a chart source. -/

noncomputable section
open CategoryTheory AtiyahSinger
namespace IndexInterop

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem relative_comp_value (f : C(X,Y)) (g : C(Y,Z)) (h : C(X,Z))
    {A : Set X} {B : Set Y} {D : Set Z}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B D) (hh : Set.MapsTo h A D)
    (e : ∀ x, g (f x) = h x) (d : ℕ) (v : relativeSingularHomology ℤ A d) :
    relativeSingularHomologyMap ℤ g hg d (relativeSingularHomologyMap ℤ f hf d v) =
      relativeSingularHomologyMap ℤ h hh d v := by
  have he : g.comp f = h := ContinuousMap.ext e
  subst h
  have p : relativeSingularHomologyMap ℤ f hf d ≫ relativeSingularHomologyMap ℤ g hg d =
      relativeSingularHomologyMap ℤ (g.comp f) hh d := by
    change HomologicalComplex.homologyMap _ d ≫ HomologicalComplex.homologyMap _ d =
      HomologicalComplex.homologyMap _ d
    rw [← HomologicalComplex.homologyMap_comp, ← relativeSingularChainsMap_comp]
  exact ConcreteCategory.congr_hom p v

variable [T2Space X] [T2Space Y]
theorem chart_source_value (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    (d : ℕ) (v : relativeSingularHomology ℤ ({x}ᶜ : Set X) d)
    (hf : Set.MapsTo e.sourceRestrict ({⟨x,hx⟩}ᶜ : Set e.source) ({e x}ᶜ : Set Y)) :
    relativeSingularHomologyMap ℤ e.sourceRestrict hf d
        ((localHomologyOpenInclusionEquiv e.source e.open_source ⟨x,hx⟩ d).symm v) =
      localHomologyChartEquiv e x hx d v := by
  let g := e.toHomeomorphSourceTarget
  let u : e.source := ⟨x,hx⟩
  let f : C(e.source,e.target) := ⟨g,g.continuous⟩
  let i : C(e.target,Y) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hf' : Set.MapsTo f ({u}ᶜ : Set e.source) ({g u}ᶜ : Set e.target) :=
    fun _ hy h ↦ hy (g.injective h)
  have hi : Set.MapsTo i ({g u}ᶜ : Set e.target) ({e x}ᶜ : Set Y) :=
    fun _ hy h ↦ hy (Subtype.ext h)
  exact (relative_comp_value f i e.sourceRestrict hf' hi hf
    (fun y ↦ (e.sourceRestrict_apply y).symm) d
    ((localHomologyOpenInclusionEquiv e.source e.open_source u d).symm v)).symm

end IndexInterop

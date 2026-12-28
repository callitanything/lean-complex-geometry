module

public import ComplexGeometry.Topology.Cohomology.Support.SupportedPoint
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# Reading a cohomology class supported at one point of a complex curve
-/

public section

open CategoryTheory TauCeti Set Module
open scoped Manifold ContDiff

namespace ComplexGeometry.Singular.Supported

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  {M : ModuleCat.{0} ℤ} {n : ℕ}

theorem pullback_congr {f g : C(Y,X)} {S : Set X} {T : Set Y}
    (h : f = g) (hf : MapsTo f Tᶜ Sᶜ) (hg : MapsTo g Tᶜ Sᶜ) (a : Supported S M n) :
    pullback f hf a = pullback g hg a := by
  subst g
  rfl

theorem injective_localEval_nearPoint {E : Type} [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
    (hd : finrank ℝ E = n) {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) (o : LocalOrientation X x n) :
    Function.Injective (localEval (M := M)
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ n).symm o)) := by
  let W : TopologicalSpace.Opens X := ⟨U,hU⟩
  let z : W := ⟨x,hx⟩
  exact (bijective_localEval (X := W) (x := z) (chartAt E z)
    (mem_chart_source E z) hd _).1

variable [T2Space B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- A class on a pointed curve can be read on the plane by preserving
its evaluation on the local orientation. -/
theorem pullback_curvePoint_eq {b : B} (v : Supported {b} M 2)
    (a : Supported ({0} : Set ℂ) M 2)
    (ha : localEval (Complex.orientation.localOrientation Complex.finrank_real_complex) a =
      localEval (complexHomologicalOrientation B b) v)
    {S : Set X} (f : C(X,B)) (hf : MapsTo f Sᶜ {b}ᶜ)
    (hs : ∀ z, f z ∈ (chartAt ℂ b).source)
    (z : C(X,ℂ)) (hz : MapsTo z Sᶜ {0}ᶜ)
    (he : ∀ y, z y = chartAt ℂ b (f y) - chartAt ℂ b b) :
    pullback f hf v = pullback z hz a := by
  let e := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  let c : C(e.source,ℂ) :=
    ⟨fun w ↦ e w - e b, e.continuousOn.domRestrict.sub continuous_const⟩
  have hc : c ⁻¹' {0} ⊆ {⟨b,hb⟩} :=
    fun w hw ↦ Subtype.ext (e.injOn w.property hb (sub_eq_zero.mp hw))
  have hc' : MapsTo c {⟨b,hb⟩}ᶜ {0}ᶜ := fun _ h h' ↦ h (hc h')
  have eq : nearPoint hb v = pullback c hc' a := by
    apply injective_localEval_nearPoint Complex.finrank_real_complex e.open_source hb
      (complexHomologicalOrientation B b)
    rw [localEval_nearPoint e.open_source]
    refine ha.symm.trans (localEval_pullback c hc _ _ ?_ a).symm
    exact localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞) b) hb
  let F : C(X,e.source) := ⟨fun w ↦ ⟨f w,hs w⟩, f.continuous.subtype_mk _⟩
  have hF : MapsTo F Sᶜ {⟨b,hb⟩}ᶜ := fun _ h h' ↦ hf h (congrArg Subtype.val h')
  have h := congrArg (pullback F hF) eq
  unfold nearPoint at h
  erw [← pullback_comp, ← pullback_comp] at h
  exact h.trans (pullback_congr (ContinuousMap.ext fun w ↦ (he w).symm) _ hz _)

end ComplexGeometry.Singular.Supported

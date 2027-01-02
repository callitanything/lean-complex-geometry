module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalDirectImage
import ComplexGeometry.Curve.LinearSeries.Pullback
import ComplexGeometry.Fibration.Tube.Section.VerticalTubeMap
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame

/-!
# Global sections of a vertical line bundle

The global comparison is complex linear even when the spaces are
infinite dimensional.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {D : Function.locallyFinsupp B ℤ} (hD : 0 ≤ D)
  (h : ∀ b, HasVerticalOrderAt hp u b (D b).toNat)

def verticalSectionsEquiv : (CurveDivisor.line D).sections ≃ₗ[ℂ] L.sections :=
  LinearEquiv.ofBijective
    (((verticalMap hp ho hD h).mapSections.restrictScalars ℂ).comp
      ((CurveDivisor.line D).pullbackSections hp)) (by
      have hbase := (CurveDivisor.line D).bijective_pullbackSections_curve hp ho hs hpr hconn
      let K := (CurveDivisor.line D).pullback hp
      let a := verticalMap hp ho hD h
      have htube := bijective_mapOn_of_vertical_order hp ho hs hpr hconn hD h
        (verticalMap_spec hp ho hD h) (⊤ : Opens B)
      change Bijective (a.mapOn (⊤ : Opens M)) at htube
      have hmap : Bijective a.mapSections := by
        constructor
        · intro s t he
          apply K.sectionsTopEquiv.injective
          apply htube.injective
          apply Subtype.ext
          funext x
          exact congrFun (congrArg Subtype.val he) x.val
        · intro v
          obtain ⟨w, hw⟩ := htube.surjective (L.sectionsTopEquiv v)
          refine ⟨K.sectionsTopEquiv.symm w, ?_⟩
          apply L.sectionsTopEquiv.injective
          apply Subtype.ext
          funext x
          have hh := congrFun (congrArg Subtype.val hw) x
          change a.val x.val * (K.sectionsTopEquiv.symm w).val x.val = v.val x.val
          have hk := congrFun (congrArg Subtype.val (K.sectionsTopEquiv.apply_symm_apply w)) x
          change (K.sectionsTopEquiv.symm w).val x.val = w.val x at hk
          rw [hk]
          exact hh
      exact hmap.comp hbase
    )

theorem verticalSectionsEquiv_canonicalSection :
    verticalSectionsEquiv hp ho hs hpr hconn hD h (CurveDivisor.canonicalSection D hD) = u := by
  exact verticalMap_spec hp ho hD h

theorem verticalSectionsEquiv_apply (f : (CurveDivisor.line D).sections)
    {x : M} (hx : D (p x) = 0) :
    (verticalSectionsEquiv hp ho hs hpr hconn hD h f).val x =
      f.val (p x) * u.val x := by
  have he := congrFun (congrArg Subtype.val (verticalMap_spec hp ho hD h)) x
  change (verticalMap hp ho hD h).val x *
    (CurveDivisor.canonicalSection D hD).val (p x) = u.val x at he
  simp only [CurveDivisor.canonicalSection_apply, hx, ↓reduceIte, mul_one] at he
  change (verticalMap hp ho hD h).val x * f.val (p x) = f.val (p x) * u.val x
  rw [he]
  ring

include ho hs hpr hconn hD h in
theorem finrank_vertical_sections :
    Module.finrank ℂ L.sections = Module.finrank ℂ (CurveDivisor.line D).sections := by
  exact (verticalSectionsEquiv hp ho hs hpr hconn hD h).finrank_eq.symm

end ComplexGeometry.LineCocycle

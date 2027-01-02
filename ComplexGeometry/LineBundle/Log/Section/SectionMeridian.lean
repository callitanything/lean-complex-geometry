module

public import ComplexGeometry.LineBundle.Log.Section.SectionLogWinding
public import ComplexGeometry.Topology.Winding.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Evaluating the integral class on small meridians

The disk can meet the complement of the nonzero locus at its center.
Use its local intersection multiplicity, including order zero for a
section nonvanishing at the center.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas.SectionLogs

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

open Singular ANNS.LineClass

variable {c : L.LogAtlas} {V : Opens M} {t : L.sections} (a : c.SectionLogs t.val V)
  {d : ℂ → M} {D : Set ℂ} {b : ℂ}
  (hD : IsOpen D) (hb : b ∈ D) (hd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d D)
  (hv : ∀ z ∈ D, z ≠ b → d z ∈ V)

include hD hb hd in
theorem analyticAt_disk_coeff :
    AnalyticAt ℂ (L.coeff t.val (L.indexAt (d b)) ∘ d) b := by
  have hb' : d b ∈ L.domain (L.indexAt (d b)) := L.mem_domain (d b)
  have hreg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff t.val (L.indexAt (d b))) (d b) :=
    (t.property _).contMDiffAt ((L.domain _).isOpen.mem_nhds hb')
  have hcomp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.coeff t.val (L.indexAt (d b)) ∘ d) b :=
    hreg.comp b (hd.contMDiffAt (hD.mem_nhds hb))
  have hc : ContDiffAt ℂ 1 _ b := hcomp.contDiffAt.of_le (by simp)
  obtain ⟨W, hW, hdiff⟩ := hc.contDiffOn le_rfl (by simp)
  exact (hdiff.differentiableOn (by simp)).analyticAt hW

include a hD hb hd hv in
theorem disk_order_ne_top :
    analyticOrderAt (L.coeff t.val (L.indexAt (d b)) ∘ d) b ≠ ⊤ := by
  intro htop
  have hz := analyticOrderAt_eq_top.mp htop
  have hpatch : ∀ᶠ z in 𝓝 b, d z ∈ c.U (d b) :=
    ((hd.contMDiffAt (hD.mem_nhds hb)).continuousAt).eventually ((c.U (d b)).isOpen.mem_nhds (c.mem (d b)))
  have hne : ∀ᶠ z in 𝓝[≠] b, z ∈ D ∧ d z ∈ c.U (d b) ∧ z ≠ b ∧
      (L.coeff t.val (L.indexAt (d b)) ∘ d) z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hD.mem_nhds hb), nhdsWithin_le_nhds hpatch,
      self_mem_nhdsWithin, nhdsWithin_le_nhds hz] with z hzD hzP hzb hzero
    exact ⟨hzD, hzP, hzb, hzero⟩
  obtain ⟨z, hzD, hzP, hzb, hzero⟩ := hne.exists
  let i : V := ⟨d z, hv z hzD hzb⟩
  have he := a.exp_branch (d b) i (d z) hzP (a.mem i)
  have : (Exp (a.branch (d b) i (d z))).val = 0 := he.trans hzero
  exact Units.ne_zero _ this

include a hD hb hd hv in
theorem eventually_periods_meridian :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ g : C(Circle, V),
      (∀ z, (g z).val = d (Winding.roundMap b r z)) ∧
        ∀ (p : Path (1 : Circle) 1), (∀ u, p u = Circle.exp (2 * Real.pi * u)) →
          a.periods (FirstHomology.map g (hurewicz 1 (.of (.mk p))).toAdd) =
            -(analyticOrderNatAt (L.coeff t.val (L.indexAt (d b)) ∘ d) b : ℤ) := by
  have ha := analyticAt_disk_coeff (L := L) (t := t) hD hb hd
  have ht := a.disk_order_ne_top hD hb hd hv
  have hpatch : ∀ᶠ z in 𝓝 b, d z ∈ c.U (d b) :=
    ((hd.contMDiffAt (hD.mem_nhds hb)).continuousAt).eventually
      ((c.U (d b)).isOpen.mem_nhds (c.mem (d b)))
  filter_upwards [Winding.eventually_roundMap (hD.mem_nhds hb),
    Winding.eventually_roundMap hpatch, Winding.eventually_turn_eq_order ha ht,
    self_mem_nhdsWithin] with r hrD hrP hrF hr
  have hne (z : Circle) : Winding.roundMap b r z ≠ b := by
    intro he
    have hd := Winding.dist_roundMap b hr z
    rw [he, dist_self] at hd
    exact (ne_of_gt hr) hd.symm
  have hcv : Continuous (fun z : Circle ↦ d (Winding.roundMap b r z)) :=
    hd.continuousOn.comp_continuous (Winding.roundMap b r).continuous hrD
  let g : C(Circle, V) := ⟨fun z ↦ ⟨d (Winding.roundMap b r z),
      hv _ (hrD z) (hne z)⟩, hcv.subtype_mk _⟩
  let f : C(Circle, ℂ) := ⟨(L.coeff t.val (L.indexAt (d b)) ∘ d) ∘
    Winding.roundMap b r, hrF.1⟩
  refine ⟨g, (fun _ ↦ rfl), ?_⟩
  intro p hp
  have hperiod := a.periods_hurewicz (d b) g (fun z ↦ hrP z) f (fun _ ↦ rfl) p
  rw [hperiod]
  have heq : (f ∘ p) = (fun u : ↑unitInterval ↦
      (L.coeff t.val (L.indexAt (d b)) ∘ d)
        (Winding.roundMap b r (Circle.exp (2 * Real.pi * u)))) := by
    funext u
    change (L.coeff t.val (L.indexAt (d b)) ∘ d) (Winding.roundMap b r (p u)) = _
    rw [hp u]
  rw [heq, hrF.2.2]

end ComplexGeometry.LineCocycle.LogAtlas.SectionLogs

module

import ComplexGeometry.Analysis.CriticalLocus.LocalCriticalValues
import ComplexGeometry.Topology.Map.Compact.DiscreteImage
import ComplexGeometry.Curve.Chart.CurveCharts
public import ComplexGeometry.Fibration.RegularValue.RegularValues
import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Discrete critical values for closed holomorphic maps to curves

A closed map suffices. There are no global countability or separation
conditions on the manifolds, and the source need not be compact.
-/

public section

open Set Filter Function TopologicalSpace IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

include hp

theorem eventually_eq_of_critical_curve (x : M) :
    ∀ᶠ y in 𝓝 x, ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) → p y = p x := by
  let e := chartAt E x
  let b := chartAt ℂ (p x)
  have hx : x ∈ e.source := mem_chart_source E x
  have hx' : p x ∈ b.source := mem_chart_source ℂ (p x)
  have ha := analyticAt_curveChart hp x (p x) (e.map_source hx) (by
    rwa [show chartAt E x = e by rfl, e.left_inv hx])
  have he := (e.continuousAt hx).eventually (eventually_eq_of_fderiv_eq_zero ha)
  filter_upwards [e.open_source.mem_nhds hx,
    (b.open_source.preimage hp.continuous).mem_nhds hx', he] with y hy hy' he'
  intro hc
  have hd := fderiv_curveChart_eq_zero hp x (p x) (e.map_source hy)
    (by rwa [show chartAt E x = e by rfl, e.left_inv hy])
    (by rwa [show chartAt E x = e by rfl, e.left_inv hy])
  apply b.injOn hy' hx'
  simpa only [Function.comp_apply, show chartAt E x = e by rfl, e.left_inv hx, e.left_inv hy]
    using he' hd

variable (hc : IsClosedMap p)
include hc

theorem closed_discrete_criticalValues_curve :
    IsClosed (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}) ∧
    IsDiscrete (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}) :=
  closed_discrete_image_of_eventually_eq hc (eventually_eq_of_critical_curve hp)

theorem finite_criticalValues_curve [CompactSpace B] :
    (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}).Finite := by
  obtain ⟨h,h'⟩ := closed_discrete_criticalValues_curve hp hc
  exact h.isCompact.finite h'

theorem dense_regularValues_curve_of_isClosedMap :
    Dense {b : B | ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)} := by
  let S := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}
  have hS : IsDiscrete S := (closed_discrete_criticalValues_curve hp hc).2
  apply dense_iff_inter_open.mpr
  intro O hO hne
  obtain ⟨b,hb⟩ := hne
  by_cases h : b ∈ S
  · obtain ⟨V,hV,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hS b h
    have hv : b ∈ V := (show b ∈ V ∩ S by rw [he]; exact rfl).1
    let e := chartAt ℂ b
    let W := (O ∩ V) ∩ e.source
    have hw : IsOpen W := (hO.inter hV).inter e.open_source
    have hbW : b ∈ W := ⟨⟨hb,hv⟩,mem_chart_source ℂ b⟩
    obtain ⟨z,hz,hz'⟩ := (Set.Countable.dense_compl ℂ (countable_singleton (e b))
      ).inter_open_nonempty _ (e.isOpen_image_of_subset_source hw inter_subset_right)
        ⟨_,b,hbW,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hz
    refine ⟨y,hy.1.1,fun x hx ↦ ?_⟩
    by_contra hn
    have hy' : y ∈ V ∩ S := ⟨hy.1.2,x,hn,hx⟩
    rw [he] at hy'
    exact hz' (congrArg e (show y = b from hy'))
  exact ⟨b,hb,fun x hx ↦ of_not_not fun hn ↦ h ⟨x,hn,hx⟩⟩

omit hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ) (hpr : IsProperMap p)

theorem compl_regularValueOpen_curve :
    (regularValueOpen e hp hpr : Set B)ᶜ =
      p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)} := by
  ext b
  change (¬ b ∈ regularValueOpen e hp hpr) ↔ _
  simp only [mem_regularValueOpen, mem_image, mem_ofPred_eq]
  push Not
  exact exists_congr fun _ ↦ and_comm

theorem isDiscrete_compl_regularValueOpen_curve :
    IsDiscrete (regularValueOpen e hp hpr : Set B)ᶜ := by
  rw [compl_regularValueOpen_curve]
  exact (closed_discrete_criticalValues_curve hp hpr.isClosedMap).2

theorem finite_compl_regularValueOpen_curve [CompactSpace B] :
    (regularValueOpen e hp hpr : Set B)ᶜ.Finite := by
  rw [compl_regularValueOpen_curve]
  exact finite_criticalValues_curve hp hpr.isClosedMap

theorem dense_regularValueOpen_curve : Dense (regularValueOpen e hp hpr : Set B) :=
  dense_regularValues_curve_of_isClosedMap hp hpr.isClosedMap

end ComplexGeometry

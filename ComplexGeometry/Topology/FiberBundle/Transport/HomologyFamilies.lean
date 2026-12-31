module

public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Sets.Opens

/-!
# Stability of homology maps in continuous families

A map on a compact test space into an open subset can be deformed with
the parameter. It suffices to have a continuous family near the initial
slice, with no control elsewhere.
-/

public section

open Filter Set TopologicalSpace
open unitInterval
open scoped Topology

namespace ComplexGeometry

namespace FirstHomology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    map f = map g := by
  obtain ⟨H⟩ := h
  have hmap := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H)
    Singular.integerCoefficients.{u} 1
  ext x
  exact CategoryTheory.ConcreteCategory.congr_hom hmap x

theorem eventually_map_eq_of_compact [CompactSpace X] {A : Type*}
    [TopologicalSpace A] [LocallyPathConnectedSpace A] {a : A} {V : Opens Y}
    {W : Set (A × X)} {f : A × X → Y} (hw : ∀ x, W ∈ 𝓝 (a, x))
    (hf : ContinuousOn f W) (g : C(X, V)) (hg : ∀ x, (g x).val = f (a, x)) :
    ∀ᶠ b in 𝓝 a, ∃ j : C(X, V), (∀ x, (j x).val = f (b, x)) ∧ map j = map g := by
  have hp (x : X) : ∀ᶠ p : A × X in 𝓝 (a, x), p ∈ W ∧ f p ∈ V := by
    have hcont : ContinuousAt f (a, x) := hf.continuousAt (hw x)
    have hv : f (a, x) ∈ V := by rw [← hg x]; exact (g x).property
    exact (show ∀ᶠ p in 𝓝 (a, x), p ∈ W from hw x).and (hcont (V.isOpen.mem_nhds hv))
  have hall : ∀ᶠ b in 𝓝 a, ∀ x : X, (b, x) ∈ W ∧ f (b, x) ∈ V := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := a) (P := fun b x ↦ (b, x) ∈ W ∧ f (b, x) ∈ V) (fun x _ ↦ hp x)
    simpa only [mem_univ, true_implies] using h
  obtain ⟨O, hOh, hOopen, haO⟩ := mem_nhds_iff.mp hall
  let P := pathComponentIn O a
  have hP : P ∈ 𝓝 a := pathComponentIn_mem_nhds (hOopen.mem_nhds haO)
  filter_upwards [hP] with b hb
  have haP : a ∈ P := mem_of_mem_nhds hP
  have hpath : JoinedIn P a b := (isPathConnected_pathComponentIn haO).joinedIn a haP b hb
  let p := hpath.somePath
  have hpO (t : I) : p t ∈ O := pathComponentIn_subset (hpath.somePath_mem t)
  have hslice (v : I × X) : (p v.1, v.2) ∈ W ∧ f (p v.1, v.2) ∈ V :=
    hOh (hpO v.1) v.2
  let H : C(I × X, V) := ⟨fun v ↦ ⟨f (p v.1, v.2), (hslice v).2⟩,
    (hf.comp_continuous ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      (fun v ↦ (hslice v).1)).subtype_mk _⟩
  let j : C(X, V) := H.comp ⟨fun x ↦ (1, x), continuous_const.prodMk continuous_id⟩
  refine ⟨j, ?_, ?_⟩
  · intro x
    change f (p 1, x) = f (b, x)
    rw [p.target]
  · apply (map_eq_of_homotopic ?_).symm
    refine ⟨⟨H, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      change f (p 0, x) = (g x).val
      rw [p.source, hg]
    · intro x
      rfl

end FirstHomology

end ComplexGeometry

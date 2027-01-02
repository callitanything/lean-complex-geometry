module

import ComplexGeometry.Manifold.Topology.SmoothlyJoined
import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
import ComplexGeometry.Manifold.Covering.Basic
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Smooth representatives of path classes

Join the endpoints of a lift in the universal cover by a smooth path.
The comparison homotopy fixes both endpoints. No compactness, separation
or finite dimension is used.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x y z : M}

private theorem homotopic_cast {x' y' : M} {p q : Path x y} (h : p.Homotopic q)
    (hx : x' = x) (hy : y' = y) : (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst x' y'
  exact h

variable (E) [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M]

theorem exists_smooth_representative (γ : Path x y) :
    ∃ (δ : Path x y) (f : ℝ → M), γ.Homotopic δ ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f ∧
      (∀ t : unitInterval, f t = δ t) ∧ (∀ t ≤ 0, f t = x) ∧ (∀ t ≥ 1, f t = y) := by
  obtain ⟨T,_,ht,_,p,hp⟩ := exists_universalCover_of_real_model E (X := M)
  let := liftAtlas E hp.isCoveringMap.isLocalHomeomorph
  let := isManifold_liftAtlas (F := E) (𝕜 := ℝ) hp.isCoveringMap.isLocalHomeomorph
  have hd := isLocalDiffeomorph_liftAtlas (F := E) (𝕜 := ℝ) hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨z,hz⟩ := hp.surjective x
  obtain ⟨Γ,he,-⟩ := hp.isCoveringMap.exists_path_lifts γ.toContinuousMap z (γ.source.trans hz.symm)
  let Γ' : Path (Γ 0) (Γ 1) := ⟨Γ,rfl,rfl⟩
  have hγ (t : unitInterval) : p (Γ t) = γ t := congrFun he t
  have hx := (hγ 0).trans γ.source
  have hy := (hγ 1).trans γ.target
  obtain ⟨g,hg,h₀,h₁⟩ := SmoothlyJoined.of_preconnectedSpace (E := E) (Γ 0) (Γ 1)
  let Δ : Path (Γ 0) (Γ 1) :=
    { toFun := fun t ↦ g t
      continuous_toFun := hg.continuous.comp continuous_subtypeVal
      source' := h₀ _ le_rfl
      target' := h₁ _ le_rfl }
  have h := homotopic_cast ((SimplyConnectedSpace.paths_homotopic Γ' Δ).map
    ⟨p,hp.continuous⟩) hx.symm hy.symm
  have eq : (Γ'.map hp.continuous).cast hx.symm hy.symm = γ :=
    Path.ext (funext hγ)
  rw [eq] at h
  exact ⟨_,p ∘ g,h,hd.contMDiff.comp hg,fun _ ↦ rfl,fun t h ↦ (congrArg p (h₀ t h)).trans hx,
    fun t h ↦ (congrArg p (h₁ t h)).trans hy⟩

theorem exists_smooth_hurewicz (x : M) (a : FirstHomology M) :
    ∃ (γ : Path x x) (f : ℝ → M), (hurewicz x (.of (.mk γ))).toAdd = a ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f ∧ (∀ t : unitInterval, f t = γ t) ∧
      (∀ t ≤ 0, f t = x) ∧ (∀ t ≥ 1, f t = x) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨b,hb⟩ := (isAbelianization_hurewicz x).surjective (.ofAdd a)
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  obtain ⟨δ,f,hδ,hf,he⟩ := exists_smooth_representative E γ
  refine ⟨δ,f,?_,hf,he⟩
  have eq : Path.Homotopic.Quotient.mk δ = b.toPath := (Quotient.sound hδ.symm).trans hγ
  have hb' : FundamentalGroup.fromPath (.mk δ) = b := congrArg FundamentalGroup.fromPath eq
  exact congrArg Multiplicative.toAdd ((congrArg (hurewicz x) hb').trans hb)

end ComplexGeometry

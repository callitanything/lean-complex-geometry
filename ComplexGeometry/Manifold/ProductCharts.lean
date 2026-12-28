module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Products of local diffeomorphisms
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {𝕜 E F E' F' H K H' K' X Y X' Y' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace H'] [TopologicalSpace K']
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace K Y]
  [TopologicalSpace X'] [ChartedSpace H' X'] [TopologicalSpace Y'] [ChartedSpace K' Y']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F K}
  {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 F' K'}
  {n : ℕ∞ω}

theorem exists_partialDiffeomorph_at {f : X → X'} (hf : IsLocalDiffeomorph I I' n f)
    (x : X) : ∃ p : PartialDiffeomorph I I' X X' n, x ∈ p.source ∧ ⇑p = f := by
  let e := (hf x).localInverse
  let p : PartialDiffeomorph I I' X X' n :=
    { toPartialEquiv :=
        { toFun := f
          invFun := e
          source := e.target
          target := e.source
          map_source' := by
            intro z hz
            have h : f z = e.symm z := by
              have he : f (e (e.symm z)) = e.symm z := (hf x).localInverse_right_inv (e.map_target hz)
              exact (congrArg f (e.right_inv hz)).symm.trans he
            rw [h]
            exact e.map_target hz
          map_target' := fun _ h ↦ e.map_source h
          left_inv' := fun _ h ↦ (hf x).localInverse_left_inv h
          right_inv' := fun _ h ↦ (hf x).localInverse_right_inv h }
      open_source := e.open_target
      open_target := e.open_source
      contMDiffOn_toFun := hf.contMDiff.contMDiffOn
      contMDiffOn_invFun := e.contMDiffOn_toFun }
  exact ⟨p, (hf x).localInverse_mem_target, rfl⟩

theorem isLocalDiffeomorph_prod {f : X → X'} {g : Y → Y'}
    (hf : IsLocalDiffeomorph I I' n f) (hg : IsLocalDiffeomorph J J' n g) :
    IsLocalDiffeomorph (I.prod J) (I'.prod J') n (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨p, hx, hp⟩ := exists_partialDiffeomorph_at hf x
  obtain ⟨q, hy, hq⟩ := exists_partialDiffeomorph_at hg y
  let t : PartialDiffeomorph (I.prod J) (I'.prod J') (X × Y) (X' × Y') n :=
    { toPartialEquiv := p.toPartialEquiv.prod q.toPartialEquiv
      open_source := p.open_source.prod q.open_source
      open_target := p.open_target.prod q.open_target
      contMDiffOn_toFun := p.contMDiffOn_toFun.prodMap q.contMDiffOn_toFun
      contMDiffOn_invFun := p.contMDiffOn_invFun.prodMap q.contMDiffOn_invFun }
  rw [← hp, ← hq]
  exact t.isLocalDiffeomorphAt _ _ _ ⟨hx, hy⟩

theorem isLocalDiffeomorph_prod_domain {f : E → X'} {g : F → Y'}
    (hf : IsLocalDiffeomorph 𝓘(𝕜, E) I' n f) (hg : IsLocalDiffeomorph 𝓘(𝕜, F) J' n g) :
    IsLocalDiffeomorph 𝓘(𝕜, E × F) (I'.prod J') n (Prod.map f g) := by
  have h := isLocalDiffeomorph_prod hf hg
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

end ComplexGeometry

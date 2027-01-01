module

public import ComplexGeometryHRR.ThreefoldRiemannRoch

public section

/-!
# Chern classes of sheaves and coordinates of the model space

The bundle recovered from a locally free sheaf depends on the coordinates only through the ring
of holomorphic functions, which is the same for all coordinates. So its Chern classes do not
depend on them.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory TopologicalSpace Opposite
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.RankDescent
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold Bundle

/-- A class of functions is determined by its regularity condition. -/
theorem functions_ext {Y : TopCat.{0}} {B B' : Functions Y}
    (h : B.toFunctionRegularity.good = B'.toFunctionRegularity.good) : B = B' := by
  obtain ⟨⟨g, _, _, _, _, _⟩, _, _, _⟩ := B
  obtain ⟨⟨g', _, _, _, _, _⟩, _, _, _⟩ := B'
  change g = g' at h
  subst h
  rfl

section Glued

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {r : ℕ}

/-- The fibers of the bundle glued from the local frames of a module. -/
abbrev Glued (B : Functions (TopCat.of X)) (M : Modules.Mod (InternalHom.space B))
    (h : Modules.Rank M r) : X → Type := GeometricDescent.Fiber (Frames.ofRank h).transition

/-- The Chern classes of the glued bundle. They depend on the ring of functions and the module
only. -/
@[expose] def gluedChern (B : Functions (TopCat.of X)) (M : Modules.Mod (InternalHom.space B))
    (h : Modules.Rank M r)
    (hfin : letI := modelTopology (H r) (Glued B M h); IsFiniteRank (Glued B M h)) (k : ℕ) :
    SingularEvenCohomology ℚ X :=
  letI := modelTopology (H r) (Glued B M h)
  letI := hfin
  evenChern (Glued B M h) (nonempty_continuousHermitianMetric (Glued B M h)).some k
end Glued

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {n : ℕ}
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {r : ℕ} (hf : HolomorphicModule.HasLocalFrames N r)

/-- The Chern classes of a sheaf are those of the bundle glued from its local frames. -/
private theorem sheafChern_eq_glued (e : E ≃L[ℂ] (Fin n → ℂ)) (k : ℕ) : sheafChernInCoordinates E X e N hf k =
    gluedChern (coordinateAtlas E X e).functions (changeBase E X e N) (rankTransport E X e N hf)
      (coefficient_finite (framedBundle E X e N hf).data) k := rfl

omit [T2Space X] [CompactSpace X] in
/-- The coordinates do not change which functions are holomorphic. -/
private theorem coordinateAtlas_functions_eq (e e' : E ≃L[ℂ] (Fin n → ℂ)) :
    (coordinateAtlas E X e).functions = (coordinateAtlas E X e').functions := by
  have h : (coordinateAtlas E X e).functions.good = (coordinateAtlas E X e').functions.good := by
    funext f x
    exact propext ((good_iff E X e f x).trans (good_iff E X e' f x).symm)
  exact functions_ext h

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- The Chern classes agree for two descriptions of one ring of functions. -/
private theorem gluedChern_congr (B B' : Functions (TopCat.of X)) (hB : B = B')
    (φ : B.toFunctionRegularity.sheaf ⟶ holomorphicStructureSheaf E X)
    (φ' : B'.toFunctionRegularity.sheaf ⟶ holomorphicStructureSheaf E X)
    (hφ : ∀ (U : Opens X) (f : B.ring U) (x : U),
      (show HolomorphicFunction E U from φ.hom.app (op U) f) x = f.val x)
    (hφ' : ∀ (U : Opens X) (f : B'.ring U) (x : U),
      (show HolomorphicFunction E U from φ'.hom.app (op U) f) x = f.val x)
    (h h' hfin hfin') (k : ℕ) :
    gluedChern (r := r) B ((SheafOfModules.restrictScalars φ).obj N) h hfin k =
      gluedChern (r := r) B' ((SheafOfModules.restrictScalars φ').obj N) h' hfin' k := by
  subst hB
  have : φ = φ' := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply RingCat.hom_ext
    apply RingHom.ext
    intro f
    exact ContMDiffMap.ext fun x ↦ (hφ U.unop f x).trans (hφ' U.unop f x).symm
  subst this
  rfl

/-- The Chern classes of a locally free sheaf do not depend on the coordinates of the model. -/
theorem sheafChern_eq_of_coordinates (e e' : E ≃L[ℂ] (Fin n → ℂ)) (k : ℕ) :
    sheafChernInCoordinates E X e N hf k = sheafChernInCoordinates E X e' N hf k :=
  gluedChern_congr E X N _ _ (coordinateAtlas_functions_eq E X e e') (structureIso E X e).hom
    (structureIso E X e').hom (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) _ _ _ _ k

/-- The Chern class of a locally free sheaf can be computed in any model coordinates. -/
theorem sheafChern_eq_inCoordinates (e : E ≃L[ℂ] (Fin n → ℂ)) (k : ℕ) :
    sheafChern E X N hf k = sheafChernInCoordinates E X e N hf k := by
  have hn : Module.finrank ℂ E = n := e.toLinearEquiv.finrank_eq.trans (by simp)
  subst n
  exact sheafChern_eq_of_coordinates E X N hf (modelCoordinates E) e k

/-- Locally free sheaves with an isomorphism between them have the same rational Chern classes,
even when their given local frame ranks differ. -/
theorem sheafChern_eq_of_iso (N' : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    {r' : ℕ} (hf' : HolomorphicModule.HasLocalFrames N' r') (hi : Nonempty (N ≅ N')) (k : ℕ) :
    sheafChern E X N hf k = sheafChern E X N' hf' k := by
  obtain ⟨i⟩ := hi
  let e := modelCoordinates E
  exact bundleChern_eq_of_sheafIso _ _
    ((framedBundleIso E X e N hf).symm ≪≫
      (SheafOfModules.restrictScalars (structureIso E X e).hom).mapIso i ≪≫
      framedBundleIso E X e N' hf') k

end IndexInterop

import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCutInteriors

/-! Placing an original piece induces the exact homeomorphism on the
interior of its quotient core, even though its ambient quotient need not
embed. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup)

local notation "Child[" c "]" => markedImage (ρ c)
local notation "C[" c "]" => coreDomain (ρ c).val.hom.range

def nativePieceInterior (c : Fin D.components) : Set (OrbitSurface (Child[c])) :=
  projection (Child[c]) '' interior C[c]

private def projectPlacedPiece
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (c : Fin D.components) : OrbitSurface (Child[c]) → OrbitSurface Γ :=
  Quotient.lift (fun z : ℍ => projection Γ (q c • z)) (by
    intro y z hRel
    obtain ⟨a,ha⟩ := (projection_eq_iff (Child[c]) y z).mp (Quotient.sound hRel)
    let g := (MulAut.conj (q c)) (a : PSL2)
    have hVertex : g ∈ (F.nativeAlgebra q).group c := ⟨a,a.property,rfl⟩
    let d : Deck Γ := ⟨g,hDeck.symm ▸ Subgroup.subset_closure (Or.inl ⟨c,hVertex⟩)⟩
    have hPhys : d • (q c • y) = q c • z := by
      change g • (q c • y) = q c • z
      simp only [g,MulAut.conj_apply,mul_smul,inv_smul_smul]
      exact congrArg (fun v : ℍ => q c • v) ha
    exact (projection_eq_iff Γ _ _).mpr ⟨d,hPhys⟩)

private theorem projectPlacedPiece_continuous
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (c : Fin D.components) :
    Continuous (F.projectPlacedPiece q Γ hDeck c) := by
  apply (isOpenQuotientMap_projection (Child[c])).isQuotientMap.continuous_iff.mpr
  exact (continuous_projection Γ).comp (Homeomorph.smul (q c)).continuous

private theorem projectPlacedPiece_openMap
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (c : Fin D.components) :
    IsOpenMap (F.projectPlacedPiece q Γ hDeck c) := by
  intro V hV
  have hEq : (F.projectPlacedPiece q Γ hDeck c) '' V =
      projection Γ '' (Homeomorph.smul (q c)) '' ((projection (Child[c])) ⁻¹' V) := by
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := projection_surjective (Child[c]) y
      exact ⟨_,⟨z,hy,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨projection (Child[c]) z,hz,rfl⟩
  rw [hEq]
  exact (isOpenQuotientMap_projection Γ).isOpenMap _
    ((Homeomorph.smul (q c)).isOpenMap _ (hV.preimage (continuous_projection (Child[c]))))

private def projectPlacedPieceInterior
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (c : Fin D.components) :
    nativePieceInterior (ρ := ρ) c → projectedPieceInterior (ρ := ρ) q Γ c :=
  fun p => ⟨F.projectPlacedPiece q Γ hDeck c p,by
    obtain ⟨z,hz,hp⟩ := p.property
    exact ⟨_,⟨z,hz,rfl⟩,congrArg (F.projectPlacedPiece q Γ hDeck c) hp⟩⟩

private theorem projectPlacedPieceInterior_openMap
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (c : Fin D.components) :
    IsOpenMap (F.projectPlacedPieceInterior q Γ hDeck c) := by
  intro V hV
  have hSrc : IsOpen (nativePieceInterior (ρ := ρ) c) :=
    (isOpenQuotientMap_projection (Child[c])).isOpenMap _ isOpen_interior
  have hBase := F.projectPlacedPiece_openMap q Γ hDeck c _
    (hSrc.isOpenMap_subtype_val _ hV)
  have hImg : (F.projectPlacedPieceInterior q Γ hDeck c) '' V =
      Subtype.val ⁻¹' ((F.projectPlacedPiece q Γ hDeck c) '' (Subtype.val '' V)) := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,hp⟩
      exact ⟨z,hz,Subtype.ext hp⟩
  rw [hImg]
  exact hBase.preimage continuous_subtype_val

private theorem projectPlacedPieceInterior_bijective
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) (c : Fin D.components) :
    Function.Bijective (F.projectPlacedPieceInterior q Γ hDeck c) := by
  constructor
  · intro p p' hEq
    obtain ⟨z,hz,hzP⟩ := p.property
    obtain ⟨z',hz',hzP'⟩ := p'.property
    have hProj : projection Γ (q c • z) = projection Γ (q c • z') := by
      change F.projectPlacedPiece q Γ hDeck c (projection (Child[c]) z) =
        F.projectPlacedPiece q Γ hDeck c (projection (Child[c]) z')
      rw [hzP,hzP']
      exact congrArg Subtype.val hEq
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ _ _).mp hProj
    have hIn : (g : PSL2) ∈ GraphSeam.generated (F.nativeAlgebra q) := hDeck ▸ g.property
    have hRet := GraphSeam.ambient_interior_return (F.nativeGeometry q)
      hPaths hIn (show q c • z ∈ (F.nativeGeometry q).interior c from ⟨z,hz,rfl⟩)
      (show (g : PSL2) • (q c • z) ∈ (F.nativeGeometry q).interior c from hg.symm ▸ ⟨z',hz',rfl⟩)
    obtain ⟨a,ha,hag⟩ := hRet.2
    let d : Deck (Child[c]) := ⟨a,ha⟩
    have hPhys : q c • (d • z) = q c • z' := by
      change q c • (a • z) = q c • z'
      change (MulAut.conj (q c)) a = (g : PSL2) at hag
      change (g : PSL2) • (q c • z) = q c • z' at hg
      calc
        q c • (a • z) = (MulAut.conj (q c)) a • (q c • z) := by
          simp only [MulAut.conj_apply,mul_smul,inv_smul_smul]
        _ = q c • z' := by rw [hag]; exact hg
    apply Subtype.ext
    rw [← hzP,← hzP']
    exact (projection_eq_iff (Child[c]) z z').mpr ⟨d,(Homeomorph.smul (q c)).injective hPhys⟩
  · intro p
    obtain ⟨_,⟨z,hz,rfl⟩,hp⟩ := p.property
    exact ⟨⟨projection (Child[c]) z,z,hz,rfl⟩,Subtype.ext hp⟩

/-- The actual child quotient interior maps homeomorphically onto its
original placed open region in the same sewn surface. -/
def nativePieceInteriorHomeomorph
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) (c : Fin D.components) :
    nativePieceInterior (ρ := ρ) c ≃ₜ projectedPieceInterior (ρ := ρ) q Γ c :=
  (Equiv.ofBijective _ (F.projectPlacedPieceInterior_bijective q Γ hDeck hPaths c))
    |>.toHomeomorphOfContinuousOpen
      (((F.projectPlacedPiece_continuous q Γ hDeck c).comp continuous_subtype_val).subtype_mk _)
      (F.projectPlacedPieceInterior_openMap q Γ hDeck c)

@[simp] theorem nativePieceInteriorHomeomorph_projection
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) (c : Fin D.components)
    (z : ℍ) (hz : z ∈ interior C[c]) :
    (F.nativePieceInteriorHomeomorph q Γ hDeck hPaths c
      ⟨projection (Child[c]) z,z,hz,rfl⟩).val = projection Γ (q c • z) := rfl

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers

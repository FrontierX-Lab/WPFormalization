import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedContinuousRetwistAlgebra
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphMarkedGeometry

/-! The same exact cofinite group at twist zero supplies the source of
the continuous monodromy at every prescribed physical twist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.GenuineChildCut
open WP.V5.Local.BasedCarrier GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

local notation "X" => (Fin r → ℝ)

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)

/-- Actual marked chambers at fixed piece tuple admit a continuous faithful
representation of one common cofinite deck group over the full twist space.
Every original primitive cusp is tracked by the same group element. -/
theorem exists_continuous_cofinite_retwist
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) :
    ∃ (q : Fin D.components → C(Fin r → ℝ,PSL2))
      (Γ₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem Γ₀.val n)
      (hol : X → Representation Γ₀),
      Continuous hol ∧ (∀ b : Deck Γ₀.val, (hol 0).hom b = b.val) ∧
      ∀ t : X, Function.Injective (hol t).hom ∧
        ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val)
          (Y : Fin D.components → Vertex Γ.val cut) (P : PeripheralSystem Γ.val n),
          (hol t).hom.range = Deck Γ.val ∧
          IsSimpleCut Γ.val cut ∧
          (∀ e, (cut e).period = x.val e ∧
            range (cut e).axis = (F.physicalRetwist t).placedAxis (fun c => q c t) (e,1)) ∧
          (∀ c, componentRegion Γ.val cut (Y c) = placedInterior (ρ := ρ) (fun j => q j t) c ∧
            Deck (componentSurface Γ.val cut (Y c)) =
              ((F.physicalRetwist t).nativeAlgebra (fun j => q j t)).group c) ∧
          ∀ j, (hol t).hom (P₀.generator j) = (P.generator j : PSL2) := by
  obtain ⟨q,hRoot,hPaths⟩ := F.exists_continuousRetwistAlgebra_tree hConn root
  let A₀ := F.continuousRetwistAlgebra q
  let K (t : X) := (F.physicalRetwist t).nativeAlgebra (fun c => q c t)
  let E (t : X) := F.continuousRetwistGeneratedEquiv q root hPaths t
  have hPt (t : X) (a b : Fin D.components) :
      ∃ w : Word (K t) a b, w.eval = 1 := by
    obtain ⟨p,hp⟩ := hPaths a b
    refine ⟨F.continuousRetwistWordAt q t p,?_⟩
    rw [continuousRetwistWordAt_eval,hp,map_one]
  have hR (t : X) : q root t = 1 :=
    congrArg (fun a : C(Fin r → ℝ,PSL2) => a t) hRoot
  let hAtlas := original_childCuffAtlas (ρ := ρ)
  obtain ⟨Γ₀,_cut₀,hDeck₀,_,_,_,_,_Y₀,P₀,_,hP₀⟩ :=
    (F.physicalRetwist 0).actual_cofinite_parent_marked_geometry (fun c => q c 0)
      hAtlas root (hR 0) (hPt 0)
  let e₀ : Deck Γ₀.val ≃* GraphSeam.generated A₀ :=
    (MulEquiv.subgroupCongr hDeck₀).trans (E 0).symm
  let m : Deck Γ₀.val →* C(Fin r → ℝ,PSL2) :=
    (GraphSeam.generated A₀).subtype.comp e₀.toMonoidHom
  let hol (t : X) : Representation Γ₀ :=
    ⟨(continuousRetwistEvaluation t).comp m⟩
  have hHol (t : X) (b : Deck Γ₀.val) :
      (hol t).hom b = (E t (e₀ b) : PSL2) :=
    (F.continuousRetwistGeneratedEquiv_apply q root hPaths t (e₀ b)).symm
  have hBase (b : Deck Γ₀.val) : (E 0 (e₀ b) : PSL2) = b.val :=
    congrArg Subtype.val ((E 0).apply_symm_apply (MulEquiv.subgroupCongr hDeck₀ b))
  refine ⟨q,Γ₀,P₀,hol,?_,fun b => (hHol 0 b).trans (hBase b),?_⟩
  · exact continuous_induced_rng.mpr (continuous_pi fun b => (m b).continuous)
  · intro t
    obtain ⟨Γ,cut,hDeck,_,_,hSimple,hCut,Y,P,hY,hP⟩ :=
      (F.physicalRetwist t).actual_cofinite_parent_marked_geometry (fun c => q c t)
        hAtlas root (hR t) (hPt t)
    refine ⟨?_,Γ,cut,Y,P,?_,hSimple,fun e => ⟨(hCut e).1,(hCut e).2.1⟩,fun c => ⟨(hY c).1,(hY c).2.2⟩,?_⟩
    · intro a b he
      apply e₀.injective
      apply (E t).injective
      exact Subtype.ext ((hHol t a).symm.trans (he.trans (hHol t b)))
    · rw [hDeck]
      ext a
      constructor
      · rintro ⟨b,rfl⟩
        rw [hHol]
        exact (E t (e₀ b)).property
      · intro ha
        obtain ⟨b,hb⟩ := ((E t).surjective.comp e₀.surjective) ⟨a,ha⟩
        exact ⟨b,(hHol t b).trans (congrArg Subtype.val hb)⟩
    · intro j
      have hC (t : X) : (E t (F.continuousRetwistCusp q j) : PSL2) =
          placedCuspDeck (ρ := ρ) (fun c => q c t) j :=
        (F.continuousRetwistGeneratedEquiv_apply q root hPaths t (F.continuousRetwistCusp q j)).trans
          (F.continuousRetwistCusp_apply q j t)
      have hEq : e₀ (P₀.generator j) = F.continuousRetwistCusp q j := by
        apply (E 0).injective
        apply Subtype.ext
        exact (hBase (P₀.generator j)).trans ((hP₀ j).trans (hC 0).symm)
      rw [hHol,hEq,hC,← hP j]

#print axioms exists_continuous_cofinite_retwist

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

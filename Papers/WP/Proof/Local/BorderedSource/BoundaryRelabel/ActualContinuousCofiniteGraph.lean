import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousPrescribedLengthGraph
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphMarkedGeometry

/-! The actual continuous word deformation develops genuine cofinite
parents, with the same finite graph and original named physical cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.CutTree WP.V5.Local.CutNielsen GraphSeam

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c} {τ : X → Fin r → ℝ}
  (F : ∀ t, PrescribedGraphFrames W₀ D st (x t) (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference.val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)

local notation "M" => C(X, PSL2)

/-- One continuous based representation yields the exact developed parent at
every parameter. Its named disjoint cuts retain the original incidence and
prescribed periods, and its label on a cusp is the actual placed end. -/
theorem exists_actual_continuous_prescribed_cofinite_graph
    (R : CofiniteSurfaceGroup) (q : Fin D.components → M) (root : Fin D.components)
    (hRoot : q root = 1)
    (hPaths : ∀ a b, ∃ z : Word (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) a b,
      z.eval = 1)
    (t₀ : X) (e : Deck R.val ≃* generated ((F t₀).nativeAlgebra (fun c => q c t₀))) :
    ∃ f : X → Representation R, Continuous f ∧
      ∀ t, Function.Injective (f t).hom ∧
        ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val)
          (C : Fin D.components → Vertex Γ.val cut) (P : PeripheralSystem Γ.val n),
          (f t).hom.range = Deck Γ.val ∧ coreDomain (Deck Γ.val) = univ ∧
          IsSimpleCut Γ.val cut ∧
          (∀ i, (cut i).period = (x t).val i ∧
            range (cut i).axis = (F t).placedAxis (fun c => q c t) (i,1)) ∧
          (∀ c, componentRegion Γ.val cut (C c) = placedInterior (ρ := ρ t) (fun c => q c t) c ∧
            Deck (componentSurface Γ.val cut (C c)) =
              ((F t).nativeAlgebra (fun v => q v t)).group c) ∧
          ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ t) (fun c => q c t) j := by
  let f := continuousPrescribedLengthRepresentation F hρ hF σ hσ q R root hPaths t₀ e
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun d => continuous_prescribed_length_representation_word
      F hρ hF σ hσ q R root hPaths t₀ e d
  refine ⟨f,hf,fun t => ?_⟩
  obtain ⟨hInj,hRange⟩ :=
    continuous_prescribed_length_representation_exact_range F hρ hF σ hσ q R root hPaths t₀ e t
  let Q := fun c => q c t
  have hQ : Q root = 1 := congrArg (fun z : M => z t) hRoot
  obtain ⟨Γ,cut,hDeck,hCore,_,hSimple,hCut,C,P,hC,hP⟩ :=
    (F t).actual_cofinite_parent_marked_geometry Q (original_childCuffAtlas (ρ := ρ t)) root hQ
      (continuous_prescribed_length_identity_paths F hρ hF σ hσ q hPaths t)
  exact ⟨hInj,Γ,cut,C,P,hRange.trans hDeck.symm,hCore,hSimple,
    fun i => ⟨(hCut i).1,(hCut i).2.1⟩,fun c => ⟨(hC c).1,(hC c).2.2⟩,hP⟩

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

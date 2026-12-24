import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetwistArbitraryOriginalWaists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedRetainedChamber
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedInitialSewing

/-! Retwisting the original refined cofinite cut gives an actual continuous
marked holonomy of its same retained mixed chamber at every parameter. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "cut" => (nativeReferencePSLAxis Γ.val l ∘ κ)

/-- Fix an original actual group on any retained subfamily and vary the
real phases of the actual refined cut. The full mixed admissibility
is retained on the same reference marking at every parameter. -/
theorem original_refined_cofinite_cut_has_actual_mixed_retwist_family
    {R : CofiniteSurfaceGroup} {a k : ℕ} {P : PeripheralSystem R.val a} {L : Fin a → ℝ}
    (root : Fin (D).components) (ι : Fin k ↪ Fin r)
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group (orderedCut l.group (κ ∘ ι)))
    (rho : BorderedWP.MarkedRepresentation P L)
    (hGroup : rho.val.hom.range = Deck (cutSurface Γ.val l (orderedCut l.group (κ ∘ ι)) z)) :
    let st := native_marked_vertex_stable l.group κ hi hs hd hf β
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (s : Fin r → ℝ)
      (q : Fin (D).components → C(Fin r → ℝ,PSL2)),
      let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
      ∃ (hPaths : ∀ a b, ∃ u : Word (F.continuousRetwistAlgebra q) a b, u.eval = 1)
        (hDeck : Deck Γ.val = generated ((F.physicalRetwist s).nativeAlgebra fun c => q c s))
        (v : Vertex Γ.val (cut ∘ ι))
        (hV : rho.val.hom.range = Deck (componentSurface Γ.val (cut ∘ ι) v))
        (σ : (Fin r → ℝ) → Representation R),
        q root = 1 ∧ z ∈ componentRegion Γ.val (cut ∘ ι) v ∧ Continuous σ ∧ σ s = rho.val ∧
        (∀ t, BorderedWP.MixedAdmissible P L (σ t)) ∧
        ∀ t d, (σ t).hom d =
          (F.continuousRetwistBetween q root hPaths s t
            (MulEquiv.subgroupCongr hDeck (actualCoarseChamberDeckEmbedding (cut ∘ ι) v rho hV d)) : PSL2) := by
  let st := native_marked_vertex_stable l.group κ hi hs hd hf β
  let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
  obtain ⟨ρ,s,q,hRoot,hPaths,hDeck,_,hAxis,_⟩ :=
    original_refined_cut_inverse_prescribed_retwist W₀ Γ l κ hi hs hd hf β root
  let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
  obtain ⟨v,hzv,_,hG⟩ := original_refined_cut_retained_chamber Γ l (κ ∘ ι) κ ι rfl z hz
  have hV : rho.val.hom.range = Deck (componentSurface Γ.val (cut ∘ ι) v) := hGroup.trans hG
  let J (u : Fin r → ℝ) := (F.physicalRetwist u).nativeAlgebra fun c => q c u
  let m : Deck R.val →* generated (J s) :=
    (MulEquiv.subgroupCongr hDeck).toMonoidHom.comp
      (actualCoarseChamberDeckEmbedding (cut ∘ ι) v rho hV)
  let σ (t : Fin r → ℝ) : Representation R :=
    ⟨(generated (J t)).subtype.comp ((F.continuousRetwistBetween q root hPaths s t).toMonoidHom.comp m)⟩
  let u (d : Deck R.val) := (F.continuousRetwistGeneratedEquiv q root hPaths s).symm (m d)
  have hσ (t : Fin r → ℝ) (d : Deck R.val) : (σ t).hom d = (u d : C(Fin r → ℝ,PSL2)) t := by
    exact F.continuousRetwistGeneratedEquiv_apply q root hPaths t (u d)
  have hContinuity : Continuous σ :=
    continuous_induced_rng.mpr (continuous_pi fun d => by
      change Continuous fun t => (σ t).hom d
      simp only [hσ]
      exact (u d : C(Fin r → ℝ,PSL2)).continuous)
  have hs₀ : σ s = rho.val := by
    apply congrArg FN.Representation.mk
    ext d
    change (F.continuousRetwistGeneratedEquiv q root hPaths s (u d) : PSL2) = rho.val.hom d
    simp only [u,MulEquiv.apply_symm_apply]
    rfl
  have hSimple : IsSimpleCut Γ.val cut := nativeReferencePSLAxes_simple Γ.val l κ hs hd
  choose d hD using hAxis
  refine ⟨ρ,s,q,hPaths,hDeck,v,hV,σ,hRoot,hzv,hContinuity,hs₀,fun t => ?_,fun _ _ => rfl⟩
  obtain ⟨Γ₁,hDeck₁,hA⟩ :=
    F.actual_prescribed_retwist_retains_mixed_chamber_of_translated_waists q root hPaths hRoot s t
      Γ cut hDeck hSimple d (fun i => (hD i).symm) ι ι.injective v rho hV
  exact hA

#print axioms original_refined_cofinite_cut_has_actual_mixed_retwist_family

end WP.V5.BoundaryRelabelProposal

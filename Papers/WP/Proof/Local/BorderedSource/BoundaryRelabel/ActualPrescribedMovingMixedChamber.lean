import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMovingAmbientMarking
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMovingCofiniteChamberPeriodicEnds

/-! Any retained coarse chamber of the original changing cofinite
sewing admits the corresponding actual moving mixed marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BasedCarrier
open WP.V5.BoundaryRelabelProposal WP.Geometry.HyperbolicModel.Axial GraphSeam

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
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousPrescribedLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "qAt[" t "]" => (fun c => q c t)
local notation "DeckAt[" t "]" => generated ((F t).nativeAlgebra qAt[t])
local notation "E[" s ";" t "]" => prescribedLengthGraphBetween F hρ hF σ hσ q root hPaths s t
local notation "L[" t ";" i ";" a "]" =>
  (q (D.edgeVertex (i,1)) t • conjugateAxis ((F t).frame i 1) a)
local notation "scale[" s ";" t ";" i "]" => ((x t).val i / (x s).val i)

set_option maxHeartbeats 1100000 in
-- The retained subgroup and each original peripheral word are cast between the two literal parents.
/-- The actual cofinite deformation transports the original retained
marked chamber with the specified new physical end lengths. -/
theorem exists_actual_prescribed_moving_mixed_chamber
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedCuffDeck W₀ D st (x t) (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s t : X) (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val) (P : PeripheralSystem Γ.val n)
    (hDeck : Deck Γ.val = DeckAt[s]) (hSimple : IsSimpleCut Γ.val cut)
    (hAxis : ∀ i, range (cut i).axis = (F s).placedAxis qAt[s] (i,1))
    (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ s) qAt[s] j)
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P₀ : PeripheralSystem R.val n₀} {L L' : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι) (c : Vertex Γ.val (cut ∘ ι))
    (ρ₀ : BorderedWP.MarkedRepresentation P₀ L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ.val (cut ∘ ι) c))
    (hNonnegative : ∀ i, 0 ≤ L' i) (hZero : ∀ i, L' i = 0 ↔ L i = 0)
    (hLabels : ∀ i : Fin n₀, 0 < L i → ∃ (j : Fin k) (d : Deck Γ.val),
      axisSet (ρ₀.val.hom (P₀.generator i)) ⊆
        (fun y : ℍ => (d : PSL2) • y) '' range (cut (ι j)).axis ∧ L' i = scale[s;t;ι j] * L i) :
    ∃ (Λ : CofiniteSurfaceGroup) (cuts : Fin r → PSLAxis Λ.val)
      (hDeck' : Deck Λ.val = DeckAt[t]),
      IsSimpleCut Λ.val cuts ∧ (∀ i, (cuts i).period = (x t).val i) ∧
      let e := (MulEquiv.subgroupCongr hDeck).trans ((E[s;t]).trans (MulEquiv.subgroupCongr hDeck'.symm))
      BorderedWP.MixedAdmissible P₀ L'
        (transportedCoarseChamberRepresentation (cut ∘ ι) c ρ₀ hGroup e) := by
  have hr : q root t = 1 := congrArg (fun f : C(X, PSL2) => f t) hRoot
  have hp := continuous_prescribed_length_identity_paths F hρ hF σ hσ q hPaths t
  obtain ⟨Λ,cuts,hDeck',_,_,hSimple',hAxes',_,P',_,hP'⟩ :=
    (F t).actual_cofinite_parent_marked_geometry qAt[t] (original_childCuffAtlas (ρ := ρ t)) root hr hp
  obtain ⟨H,hH,hEquiv,hPhase⟩ := exists_actual_prescribed_moving_length_ambient_marking_with_axes
    F hρ hF σ hσ q root hPaths hRoot hFrame s t
  let e := (MulEquiv.subgroupCongr hDeck).trans ((E[s;t]).trans (MulEquiv.subgroupCongr hDeck'.symm))
  have hAct (d : Deck Γ.val) (y : ℍ) : H ((d : PSL2) • y) = (e d : PSL2) • H y :=
    hEquiv (MulEquiv.subgroupCongr hDeck d) y
  have hPlaced (u : X) (i : Fin r) : (F u).placedAxis qAt[u] (i,1) = range (fun a : ℝ => L[u;i;a]) := by
    rw [placedAxis,← range_comp]
    rfl
  have hScale (i : Fin r) : 0 < scale[s;t;i] := div_pos ((x t).property i) ((x s).property i)
  have hWall (i : Fin r) : H '' range (cut i).axis = range (cuts i).axis := by
    rw [hAxis,(hAxes' i).2.1,hPlaced,hPlaced]
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_,(hPhase i a).symm⟩
    · rintro ⟨a,rfl⟩
      let b := (a - τ t i + scale[s;t;i] * τ s i) / scale[s;t;i]
      refine ⟨L[s;i;b],mem_range_self _,?_⟩
      rw [hPhase]
      have hMul : scale[s;t;i] * b = a - τ t i + scale[s;t;i] * τ s i := by
        dsimp only [b]
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ (hScale i).ne']
      have hB : scale[s;t;i] * b + τ t i - scale[s;t;i] * τ s i = a := by
        rw [hMul]
        abel
      rw [hB]
  have hArc (i : Fin r) (y z : ℍ) (hy : y ∈ range (cut i).axis) (hz : z ∈ range (cut i).axis) :
      dist (H y) (H z) = scale[s;t;i] * dist y z := by
    rw [hAxis,hPlaced] at hy hz
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hz
    have hIso (u : X) : Isometry (fun a : ℝ => L[u;i;a]) :=
      (isometry_smul ℍ (q (D.edgeVertex (i,1)) u)).comp (isometry_conjugateAxis ((F u).frame i 1))
    rw [hPhase,hPhase,(hIso t).dist_eq,(hIso s).dist_eq,Real.dist_eq,Real.dist_eq]
    have hh : scale[s;t;i] * a + τ t i - scale[s;t;i] * τ s i -
        (scale[s;t;i] * b + τ t i - scale[s;t;i] * τ s i) = scale[s;t;i] * (a-b) := by ring
    rw [hh,abs_mul,abs_of_pos (hScale i)]
  obtain ⟨C,_,hC,hStab⟩ := original_wall_homeomorph_chambers_and_stabilizers
    cut cuts H e hAct hWall ι
  have hCusp := (actual_prescribed_moving_length_parabolics F hρ hF σ hσ q root hPaths s t
    Γ.val Λ.val P P' hDeck hDeck' hP hP').2
  have hRestrict {J : SurfaceGroup} (a : Fin r → PSLAxis J) (h : IsSimpleCut J a) :
      IsSimpleCut J (a ∘ ι) :=
    ⟨fun i => h.1 (ι i),fun i j hij => h.2 (ι i) (ι j) (hι.ne hij)⟩
  refine ⟨Λ,cuts,hDeck',hSimple',fun i => (hAxes' i).1,?_⟩
  exact original_moving_mixed_cofinite_chamber_retains_admissibility (cut ∘ ι) (cuts ∘ ι)
    c (C c) ρ₀ hGroup e L' hNonnegative hZero (hRestrict cut hSimple) (hRestrict cuts hSimple')
    (hStab c) H hH hAct (hC c) hCusp (fun i => scale[s;t;ι i]) (fun i => hScale (ι i))
    (fun i => hArc (ι i)) hLabels

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

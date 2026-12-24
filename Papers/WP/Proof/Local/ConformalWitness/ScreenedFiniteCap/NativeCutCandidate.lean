import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCandidateCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalWaistSides

/-! Read a physical waist in the same true WP cut catalogue and rule out
each bounded planar cusp count from the actual original side areas. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.RawFibre
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.AnnularMean WP.RandomGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
open FiniteCut.MarkedCut (cutData)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X
local notation "l" => CoherentLift.chosenSourceLift (BorderedGeometry.surface B)
local notation "Δ" => (l).group
local notation "π" => OrbitSurface.projection Δ
local notation "hf" => CoherentLift.source_lift_finite_area (BorderedGeometry.surface B) (hc g n X) l
local notation "β" => sourceCuspEquiv W0 g n hs X
local instance : DiscreteTopology (l).group := CoherentLift.source_lift_discrete (B).surface l
local instance : IsCancelSMul (l).group ℍ := CoherentLift.source_lift_free (B).surface l

private theorem cutData_congr_one
    (κ η : Fin 1 → Classes.Primitive Δ) (eq : κ = η)
    (hk : Function.Injective κ) (he : Function.Injective η)
    (hks : ∀ i, InjOn (π ∘ (Classes.representative Δ (κ i)).axis) (Ico 0 (Classes.length Δ (κ i))))
    (hes : ∀ i, InjOn (π ∘ (Classes.representative Δ (η i)).axis) (Ico 0 (Classes.length Δ (η i))))
    (hkd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hed : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (η i)) (Classes.trace Δ (η j))) :
    cutData Δ κ hk hks hkd hf β = cutData Δ η he hes hed hf β := by
  subst η
  rfl

/-- For the actual simple SL primitive, the one-waist WP window uses
exactly its physical trace, true cut components and original cusp labels. -/
theorem original_simple_waist_window
    (c : Classes.Primitive Δ) (L : ℝ) (hLen : Classes.length Δ c ≤ L)
    (hSimple : InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c))) :
    ∃ σ : Window B 1 L,
      nativeTuple B (hc g n X) l σ 0 = c ∧
      descriptor B (hc g n X) l β σ = singletonWaistCutData Δ c hSimple hf β := by
  let E := CoherentLift.primitiveEquiv (B).surface (hc g n X) (B).curves l
  let γ := E.symm c
  have he : E γ = c := E.apply_symm_apply _
  have hL : (B).curves.length γ ≤ L := by
    rw [← CoherentLift.primitiveEquiv_length (B).surface (hc g n X) (B).curves l γ]
    change Classes.length Δ (E γ) ≤ L
    rwa [he]
  have hS : SimpleTrace B γ := by
    apply (PrimitiveTransport.primitiveEquiv_simpleTrace_iff B (hc g n X) l γ).mpr
    change InjOn (π ∘ (Classes.representative Δ (E γ)).axis) (Ico 0 (Classes.length Δ (E γ)))
    rwa [he]
  let σ := (oneWindowEquiv B L).symm ⟨γ,(mem_actualSimpleFamily B L γ).mpr ⟨hL,hS⟩⟩
  refine ⟨σ,he,?_⟩
  apply cutData_congr_one A hc W0 hs X
  exact funext fun _ => he

/-- If one observes areas above `2πK` on both sides and the sides
are different whenever this waist separates, its true cut is a
nonleading type or has a planar vertex beyond the first K cusp counts. -/
theorem candidate_of_two_large_original_sides
    (K : ℕ) (L : ℝ) (c : Classes.Primitive Δ) (hLen : Classes.length Δ c ≤ L)
    (hSimple : InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (x y : OrbitSurface Δ) (hx : x ∉ Classes.trace Δ c) (hy : y ∉ Classes.trace Δ c)
    (hDifferent : (singletonWaistCutData Δ c hSimple hf β).components = 2 →
      y ∉ connectedComponentIn (Classes.trace Δ c)ᶜ x)
    (hX : ENNReal.ofReal (2*Real.pi*(K : ℝ)) <
      OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ x))
    (hY : ENNReal.ofReal (2*Real.pi*(K : ℝ)) <
      OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ y)) :
    c ∈ originalX1CandidateWaists A hc W0 hs X K L := by
  obtain ⟨σ,hcσ,he⟩ := original_simple_waist_window A hc W0 hs X c L hLen hSimple
  apply (mem_originalX1CandidateWaists A hc W0 hs X K L c).mpr
  refine ⟨σ,?_,hcσ⟩
  let D := singletonWaistCutData Δ c hSimple hf β
  have hConn : D.ConnectedWithin Finset.univ := by
    rw [show D = descriptor B (hc g n X) l β σ from he.symm]
    exact descriptor_connected B (hc g n X) l β σ
  rw [he]
  rcases OneEdgeCut.components_one_or_two D hConn with hOne | hTwo
  · exact Or.inl hOne
  · by_cases hAll : ∀ a, 1 ≤ D.genus a
    · exact Or.inr (Or.inl ⟨hTwo,hAll⟩)
    · push Not at hAll
      obtain ⟨a,ha⟩ := hAll
      have hPlanar : D.genus a = 0 := by omega
      let S := D.cuspSet {a}
      have hBig : K+2 ≤ S.card := by
        by_contra hh
        have hSmall : S.card ≤ K+1 := by omega
        rcases small_planar_vertex_bounds_one_original_side Δ c hSimple hf β hConn hTwo a
            hPlanar K hSmall x y hx hy (hDifferent hTwo) with h | h
        · exact hX.not_ge h
        · exact hY.not_ge h
      have hN : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      let j := S.card - (K+2)
      have hj : j ∈ Finset.range (n-K-1) := Finset.mem_range.mpr (by dsimp only [j]; omega)
      have hSize : S.card = j+K+2 := by dsimp only [j]; omega
      exact Or.inr (Or.inr ⟨j,hj,S,OneEdgeCut.genus_zero_planarSide D hConn hTwo a hPlanar,hSize⟩)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap

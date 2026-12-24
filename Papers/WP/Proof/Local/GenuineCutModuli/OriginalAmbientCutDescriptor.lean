import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientNativeDescriptor

/-! The same original source marking carries native geodesic cut
incidences into the canonical coherent lift of the original WP sample. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 350000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

private theorem original_raw_cutData_tuple_congr (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] {r n : ℕ} (κ η : Fin r → Classes.Primitive Δ)
    (hi : Injective κ) (hi' : Injective η)
    (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
      (Ico 0 (Classes.length Δ (κ e))))
    (hs' : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘ (Classes.representative Δ (η e)).axis)
      (Ico 0 (Classes.length Δ (η e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (η i)) (Classes.trace Δ (η j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (h : κ = η) : cutData Δ κ hi hs hd hf β = cutData Δ η hi' hs' hd' hf β := by
  subst η
  rfl

/-- The original geometric descriptor depends on the literal ordered native tuple. -/
alias original_native_cut_descriptor_tuple_congr := original_raw_cutData_tuple_congr

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance ambientRecordedDescriptorDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientRecordedDescriptorFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

variable (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "Λ" => SB.group g n hg X
local notation "m" => chosenSourceLift (B).surface
local notation "hAreaΛ" => source_lift_finite_area (B).surface (hc g n X) (m)

/-- Rebuilding the unique original window from the prescribed actual
axes preserves the original descriptor literally after native transport. -/
theorem original_ambient_descriptor_eq_of_nativeTuple
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    {W : ℝ} (ω : Window B r W) (b : Fin r → PSLAxis Λ) (hb : IsSimpleCut Λ b)
    (hTuple : nativeTuple B (hc g n X) (m) ω = prescribedNativeTuple Λ (m) b) :
    let κ := prescribedNativeTuple Λ (m) b
    let hκ := prescribedNativeTuple_simple_disjoint Λ (m) b hb
    descriptor B (hc g n X) (m) (β X) ω = cutData (m).group κ hκ.1 hκ.2.1 hκ.2.2 hAreaΛ (β X) := by
  dsimp only
  let κ₀ := nativeTuple B (hc g n X) (m) ω
  let κ₁ := prescribedNativeTuple Λ (m) b
  obtain ⟨hi,hs,hd⟩ := prescribedNativeTuple_simple_disjoint Λ (m) b hb
  exact original_raw_cutData_tuple_congr (m).group κ₀ κ₁
    (nativeTuple_injective B (hc g n X) (m) ω) hi
    (nativeTuple_simple B (hc g n X) (m) ω) hs
    (nativeTuple_disjoint B (hc g n X) (m) ω) hd hAreaΛ (β X) hTuple

end WP.V5.GenuineChildCut

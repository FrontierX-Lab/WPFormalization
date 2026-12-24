import Papers.WP.Proof.Local.GreenSmoothExhaustion
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledGreenLimit

/-! The smooth exhaustion has an actual finite positive minimal limit at
every pole of a punctured disc, for the original hyperbolic metric. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology UpperHalfPlane MatrixGroups ENNReal Manifold ContDiff
namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Q₁" => OrbitSurface Γ
local notation "π₁" => OrbitSurface.projection Γ

/-- The finite-domain kernels and the actual positive minimal kernel are
on the same complete quotient. The value at the pole is never compared. -/
def SmoothMinimalGreenAt (o : Q₁) : Prop :=
  ∃ (D : ℕ → Set Q₁) (w : ℕ → Q₁ → ℝ),
    (∀ n, IsOpen (D n) ∧ IsConnected (D n) ∧ IsCompact (closure (D n)) ∧ o ∈ D n ∧
      (frontier (D n)).Nonempty ∧ HasNativeSmoothBoundary Γ (D n)) ∧
    (∀ n, closure (D n) ⊆ D (n+1)) ∧ (⋃ n, D n) = univ ∧
    (∀ n, w n o = 0) ∧ (∀ n q, q ∉ D n → w n q = 0) ∧
    (∀ n, ContinuousOn (w n) (closure (D n) \ {o})) ∧
    (∀ n q, q ∈ frontier (D n) → w n q = 0) ∧
    (∃ hH : ∀ n (z : ℍ), π₁ z ∈ D n \ {o} → HarmonicAt (realComplexLift Γ (w n)) (z : ℂ),
      ∀ n, HasGreenUnitSource Γ (D n) o (w n) (hH n)) ∧
    (∀ n, ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |w n q - actualGreenLogPole Γ o q| ≤ B) ∧
    (∀ n q, q ∈ D n \ {o} → 0 < w n q) ∧ (∀ q, Monotone (fun n => w n q)) ∧
    let L := fun q => ⨆ n, w n q
    (∀ q ≠ o, Tendsto (fun n => w n q) atTop (𝓝 (L q)) ∧ 0 < L q) ∧
    (∃ hH : ∀ z : ℍ, π₁ z ≠ o → HarmonicAt (realComplexLift Γ L) (z : ℂ),
      HasGreenUnitSource Γ univ o L (fun z hz => hH z hz.2)) ∧
    (∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |L q - actualGreenLogPole Γ o q| ≤ B) ∧
    ∀ v : Q₁ → ℝ, (∀ q ≠ o, 0 ≤ v q) →
      (∀ z : ℍ, π₁ z ≠ o → HarmonicAt (realComplexLift Γ v) (z : ℂ)) →
      (∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |v q - actualGreenLogPole Γ o q| ≤ B) →
      ∀ q ≠ o, L q ≤ v q

theorem smooth_minimal_green_of_filled_disc (hInf : OrbitSurface.area Γ univ = ⊤)
    (hDisk : Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ WP.V5.Local.unitDisc)) (o : Q₁) :
    SmoothMinimalGreenAt Γ o := by
  obtain ⟨a,rfl⟩ := OrbitSurface.projection_surjective Γ o
  let p := π₁ a
  obtain ⟨v,hv,hvH,hvL⟩ := actual_normalized_green_exists_of_filled_disk Γ p hDisk
  obtain ⟨D,w,hD,hN,hC,hV,hE,hCont,hB,⟨hH,hUnit⟩,hR,_,hP,hM⟩ :=
    smooth_green_exhaustion Γ a hInf
  have hU n := (hD n).1
  have hConn n := (hD n).2.1
  have hK n := (hD n).2.2.1
  have ho n := (hD n).2.2.2.1
  have hMono : Monotone D := monotone_nat_of_le_succ fun n => subset_closure.trans (hN n)
  have hLim (q : Q₁) (hq : q ≠ p) :
      Tendsto (fun n => w n q) atTop (𝓝 (⨆ n, w n q)) := by
    apply tendsto_atTop_ciSup (hM q)
    refine ⟨v q, forall_mem_range.mpr fun n => ?_⟩
    have h := actual_green_exhaustion_minimal_of_normalized_poles Γ p
      (fun _ => D n) (fun _ => hU n) (fun _ => hConn n) (fun _ => hK n)
      (fun _ => ho n) (fun _ => w n) (fun _ => hE n) (fun _ => hCont n)
      (fun _ => hB n) (fun _ => hH n) (fun _ => hR n)
      (fun _ _ => by rw [ciSup_const]; exact tendsto_const_nhds) v hv hvH hvL q hq
    rwa [ciSup_const] at h
  have hHL := actual_green_exhaustion_limit_harmonic Γ p D hU hMono hC w hM hH hLim
  have hpos (q : Q₁) (hq : q ≠ p) : 0 < ⨆ n, w n q := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show q ∈ ⋃ n, D n by rw [hC]; exact mem_univ _)
    exact (hP n q ⟨hn,hq⟩).trans_le (ge_of_tendsto (hLim q hq)
      ((eventually_ge_atTop n).mono fun _ h => hM q h))
  exact ⟨D,w,hD,hN,hC,hV,hE,hCont,hB,⟨hH,hUnit⟩,hR,hP,hM,
    fun q hq => ⟨hLim q hq,hpos q hq⟩,
    ⟨hHL,actual_green_exhaustion_limit_unit_source Γ p D hU hMono hC w hM hH hUnit hLim⟩,
    actual_green_exhaustion_limit_has_normalized_log_pole Γ p D hU hConn hK ho hMono hC
      w hM hE hCont hB hH (fun n q hq => (hP n q hq).le) hR hLim,
    actual_green_exhaustion_minimal_of_normalized_poles Γ p D hU hConn hK ho w hE
      hCont hB hH hR hLim⟩
end WP.V5.Local.ConformalWitness.AnchoredHull

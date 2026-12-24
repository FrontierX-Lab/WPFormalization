import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialTerminalData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAxialCompression

/-! Compress the whole aligned physical parallel family with the exact
time parameter of every ambient endpoint. -/

noncomputable section
set_option autoImplicit false
open Function Filter Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

local notation "π" => OrbitSurface.projection Γ

/-- The original Fermi compression acts on all actual original parallel
parametrizations, while keeping each point's starting phase and deck. -/
theorem exists_actual_fermi_class_compression_with_original_parameters
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (L : C(unitInterval, ℍ)) (hLift : ∀ t, π (L t) = f.map t)
    (γ : Γ) (hEnd : L 1 = (γ : SL(2, ℝ)) • L 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxisClosed : IsClosed (π '' range (hyperbolicAxis γ hγ)))
    (ρ : ℝ) (hρPos : 0 < ρ)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (u : ℕ → Icc (0 : ℝ) 1) (hu0 : (u 0).val = 1) (huPos : ∀ k, 0 < (u k).val)
    (huAnti : Antitone fun k => (u k).val) (huZero : Tendsto (fun k => (u k).val) atTop (𝓝 0))
    {n : ℕ} (r : Fin n → ℝ) (hRadii : Injective r) (hInner : ∀ i, |r i| < ρ)
    (p : Fin n → ℝ → ℍ) (hp : ∀ i, ContDiff ℝ ∞ (fun t => (p i t : ℂ)))
    (hpDeck : ∀ i t, p i (t+1) = γ • p i t) :
    let P := conjugator γ hγ
    let axis := π '' range (hyperbolicAxis γ hγ)
    let region (k : ℕ) := cthickening ((u k).val * ρ) axis
    (∀ i, range (p i) ⊆ range (fun s : ℝ => P • fermiPoint (r i) s)) →
    (∀ a : ℝ, 0 < a → a ≤ 1 → ∀ i s, π (P • fermiPoint (a * r i) s) ∈ interior (imageDomain Γ C)) →
    ∃ (A : ℕ → CompactCutIsotopy Γ C) (w : ℕ → Fin n → ℝ → ℍ),
      (∀ k, IsClosed (region k)) ∧ Antitone region ∧ (⋂ k, region k) = axis ∧
      (∀ k t x, x ∉ region k → (A k).map t x = x) ∧ w 0 = p ∧
      (∀ k i t, (A k).coverLift (1,w k i t) = w (k+1) i t) ∧
      (∀ k i, ContDiff ℝ ∞ (fun t => (w k i t : ℂ))) ∧
      (∀ k i t, w k i (t+1) = γ • w k i t) ∧
      (∀ k i, range (w k i) ⊆ range (fun s : ℝ => P • fermiPoint ((u k).val * r i) s)) ∧
      ∀ k i t, π (w k i t) ∈ region k := by
  let P := conjugator γ hγ
  let ell := translationLength γ
  let d := originalFermiSecantChart P
  let axis := π '' range (hyperbolicAxis γ hγ)
  let region (k : ℕ) := cthickening ((u k).val * ρ) axis
  have hEll : ell ≠ 0 := (translationLength_pos γ hγ).ne'
  dsimp only
  intro hRange hInside
  obtain ⟨A,hClosed,hAnti,hLim,hIn,hFix,hAction⟩ := exists_ambient_axial_compression_sequence_proved Γ (C := C) f hf L hLift
    γ hEnd hγ hAxisClosed ρ hρPos hρ u huPos huAnti huZero r (fun _ => 0) (fun _ => 1)
    hRadii hInner (fun _ => Or.inl rfl) (by
      intro a ha ha' i s
      exact hInside a ha ha' i (ell * (0 + 1 * s)))
  let w : ℕ → Fin n → ℝ → ℍ := Nat.rec p (fun k prev i t => (A k).coverLift (1,prev i t))
  let phase (i : Fin n) (t : ℝ) := (d (p i t)).re/ell
  have hPhys (k : ℕ) (i : Fin n) (s : ℝ) :
      (A k).coverLift (1,P • fermiPoint ((u k).val * r i) (ell*s)) =
        P • fermiPoint ((u (k+1)).val * r i) (ell*s) := by
    simpa only [one_mul,zero_add] using hAction k i s
  have hPoint (k : ℕ) (i : Fin n) (t : ℝ) :
      w k i t = P • fermiPoint ((u k).val * r i) (ell * phase i t) := by
    induction k with
    | zero =>
      change p i t = _
      rw [hu0,one_mul]
      have hh : p i t ∈ range (fun s : ℝ => P • fermiPoint (r i) s) := hRange i (mem_range_self t)
      obtain ⟨s,hs⟩ := hh
      have he : ell * phase i t = s := by
        change ell * ((d (p i t)).re / ell) = s
        rw [mul_div_cancel₀ _ hEll,← hs,originalFermiSecantChart_point]
      rw [he]
      exact hs.symm
    | succ k hk =>
      change (A k).coverLift (1,w k i t) = _
      rw [hk,hPhys]
  have hw (k : ℕ) (i : Fin n) : ContDiff ℝ ∞ (fun t => UpperHalfPlane.coe (w k i t)) := by
    induction k with
    | zero => exact hp i
    | succ k hk => exact (A k).smooth_endpoint_coverLift (w k i) hk
  have hWDeck (k : ℕ) (i : Fin n) (t : ℝ) : w k i (t+1) = γ • w k i t := by
    induction k with
    | zero => exact hpDeck i t
    | succ k hk =>
      change (A k).coverLift (1,w k i (t+1)) = _
      rw [hk,(A k).coverLift_smul]
  refine ⟨A,w,hClosed,hAnti,hLim,hFix,rfl,fun _ _ _ => rfl,hw,hWDeck,?_,?_⟩
  · intro k i x hx
    obtain ⟨t,rfl⟩ := hx
    exact ⟨ell * phase i t,(hPoint k i t).symm⟩
  · intro k i t
    rw [hPoint]
    simpa only [one_mul,zero_add] using hIn k i (phase i t)

end WP.Spectral.RelativeGeodesic

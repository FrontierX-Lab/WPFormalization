import Papers.WP.Proof.Critical.TrueCutRecording.CutIntegrationTarget

/-! A literal cut descriptor identifies the bounded topology-orbit sum
with the original physical ordered primitive window. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps

universe u v w z
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) {g n r : ℕ} (o : T.Orbit g n r)
  (β : ∀ x : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n x).surface).group)
  (x : G.Moduli g n (fun _ => 0)) (W : ℝ)

local notation "B" => A.model g n x
local notation "a" => A.primitiveEquiv g n x
local notation "D" => T.cut o
local notation "L" => chosenSourceLift (B).surface
local notation "C" => AC.complete_domain g n x

/-- For the exact descriptor test, the same physical tuples and their
lengths give both bounded ordered sums. -/
theorem actual_orbitSum_eq_physical_window
    (hCut : ∀ σ : Window B r W,
      Nonempty ((descriptor B C L (β x) σ).Isomorphism D) ↔
        T.orbitMem o x ((a).symm ∘ σ.val))
    (F : (Fin r → ℝ) → ℝ≥0∞) :
    T.orbitSum o ({y | ∀ i, y i ≤ W}.indicator F) x =
      trueShapeLengthSum A AC.complete_domain β D W F x := by
  classical
  let O := {κ : Fin r → H.Primitive g n x // T.orbitMem o x κ}
  let S : Set O := {q | ∀ i, H.length (q.val i) ≤ W}
  let V : Set (Window B r W) := {σ | Nonempty ((descriptor B C L (β x) σ).Isomorphism D)}
  let p (q : S) : Fin r → (B).curves.Primitive := (a) ∘ q.val.val
  let f (q : S) : Window B r W := ⟨p q, (a).injective.comp (T.orbit_injective o x _ q.val.property),
    fun i => (AC.simple_iff g n x (q.val.val i)).mp (T.orbit_simple o x _ q.val.property i),
    fun i j hij => (AC.disjoint_iff g n x (q.val.val i) (q.val.val j)
      (fun e => hij (T.orbit_injective o x _ q.val.property e))).mp
        (T.orbit_disjoint o x _ q.val.property i j hij),
    fun i => (A.length_eq g n x (q.val.val i)).trans_le (q.property i)⟩
  have hPush (q : S) : (a).symm ∘ (f q).val = q.val.val := by
    funext i
    exact (a).symm_apply_apply (q.val.val i)
  let e : S ≃ V := Equiv.ofBijective
    (fun q => ⟨f q,(hCut (f q)).mpr ((hPush q).symm ▸ q.val.property)⟩)
    ⟨fun q z h => by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      apply (a).injective
      exact congrArg (fun σ : V => σ.val.val i) h,
      fun σ => by
        let κ := (a).symm ∘ σ.val.val
        let q₀ : O := ⟨κ,(hCut σ.val).mp σ.property⟩
        have hL (i : Fin r) : (B).curves.length (σ.val.val i) = H.length (κ i) := by
          have h := A.length_eq g n x (κ i)
          change (B).curves.length ((a) ((a).symm (σ.val.val i))) = H.length (κ i) at h
          rwa [(a).apply_symm_apply] at h
        let q : S := ⟨q₀,fun i => (hL i).symm.trans_le (σ.val.property.2.2.2 i)⟩
        refine ⟨q,Subtype.ext (Subtype.ext ?_)⟩
        funext i
        exact (a).apply_symm_apply (σ.val.val i)⟩
  let F₁ (q : O) := F (fun i => H.length (q.val i))
  let F₂ (σ : Window B r W) := F (fun i => (B).curves.length (σ.val i))
  calc
    _ = ∑' q : S, F₁ q.val := (tsum_subtype S F₁).symm
    _ = ∑' σ : V, F₂ σ.val := by
      rw [←e.tsum_eq (fun σ : V => F₂ σ.val)]
      apply tsum_congr
      intro q
      apply congrArg F
      funext i
      exact (A.length_eq g n x (q.val.val i)).symm
    _ = _ := tsum_subtype V F₂

end WP.V5.GenuineChildCut

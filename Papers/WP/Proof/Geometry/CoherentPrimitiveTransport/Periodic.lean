import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Geometry.HyperbolicAxisCongruence

noncomputable section
universe x
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PrimitiveTransport
open Set
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge

/-- Half-open fundamental-interval injectivity detects precisely the actual
integer periods of any periodic map. No metric assumption is needed. -/
theorem period_congruence_of_injOn {X : Type x} (f : ℝ → X) (P : ℝ) (hP : 0 < P)
    (hperiod : Function.Periodic f P) (hinj : Set.InjOn f (Ico 0 P))
    (s t : ℝ) (he : f s = f t) : ∃ n : ℤ, t = s + (n : ℝ) * P := by
  have hs : f (toIcoMod hP 0 s) = f s := hperiod.sub_zsmul_eq (toIcoDiv hP 0 s)
  have ht : f (toIcoMod hP 0 t) = f t := hperiod.sub_zsmul_eq (toIcoDiv hP 0 t)
  have hmods := hinj (toIcoMod_mem_Ico' hP s) (toIcoMod_mem_Ico' hP t)
    (hs.trans (he.trans ht.symm))
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hP (a := 0) (b := s) (c := t)).mp hmods
  rw [zsmul_eq_mul] at hn
  exact ⟨n, by linarith⟩

theorem rawAxis_projected_periodic (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (a : PrimitiveAxis (DeckGroup Γ) univ) :
    Function.Periodic (OrbitSurface.projection Γ ∘ a.axis) a.period := by
  let δ := (deckEquiv Γ).symm a.deck
  have he : a.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply a.deck).symm
  intro t
  have ht := a.translates t
  rw [he, deckEquiv_apply] at ht
  change OrbitSurface.projection Γ (a.axis (t + a.period)) =
    OrbitSurface.projection Γ (a.axis t)
  rw [← ht]
  exact OrbitSurface.projection_smul Γ δ (a.axis t)

/-- Simplicity on the full original period interval is independent of the
raw axis chosen in the SAME actual unoriented primitive conjugacy class. -/
theorem rawAxis_injOn_iff_of_relation (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (a b : PrimitiveAxis (DeckGroup Γ) univ) (hab : conjugateOrInverse a.deck b.deck) :
    Set.InjOn (OrbitSurface.projection Γ ∘ a.axis) (Ico 0 a.period) ↔
      Set.InjOn (OrbitSurface.projection Γ ∘ b.axis) (Ico 0 b.period) := by
  constructor
  · intro ha
    exact FreeLoops.injOn_Ico_of_period_congruence _ b.period b.period_pos
      (FreeLoops.primitiveAxis_congruence_of_relation Γ a b hab
        (period_congruence_of_injOn _ a.period a.period_pos
          (rawAxis_projected_periodic Γ a) ha))
  · intro hb
    exact FreeLoops.injOn_Ico_of_period_congruence _ a.period a.period_pos
      (FreeLoops.primitiveAxis_congruence_of_relation Γ b a (Classes.relation_symm Γ hab)
        (period_congruence_of_injOn _ b.period b.period_pos
          (rawAxis_projected_periodic Γ b) hb))

end WP.V5.Stage1.PrimitiveTransport

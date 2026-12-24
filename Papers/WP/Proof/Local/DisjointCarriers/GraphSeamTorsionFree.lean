import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamWords
import Papers.WP.Proof.Local.PrimitiveWindowDefinitions

/-! A nonempty word of minimal crossing length among its conjugates
has an invariant exterior zone. A torsion word therefore conjugates
into one of the prescribed vertex groups. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set

namespace WP.V5.Stage1.DisjointCarriers.GraphSeam

variable {V E G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  {A : Algebra V E G}

namespace Word

private theorem crossings_append {a b c : V} (u : Word A a b) (w : Word A b c) :
    (u.append w).crossings = u.crossings + w.crossings := by
  induction u with
  | here v h => cases w <;> simp only [append,crossings,Nat.zero_add] <;> rfl
  | step e g tail ih => simp only [append,crossings,ih]; omega

private theorem zone_here_append_eq_image (P : Geometry A X) {a b : V}
    (g : A.group a) (w : Word A a b) :
    ((Word.here a g).append w).zone P = (fun x : X => g.val • x) '' w.zone P := by
  cases w with
  | here h =>
    change P.interior a = (fun x : X => g.val • x) '' P.interior a
    apply Subset.antisymm
    · intro x hx
      exact ⟨(g⁻¹).val • x,P.preserves a g⁻¹ x hx,by simp only [Subgroup.coe_inv,smul_inv_smul]⟩
    · rintro x ⟨y,hy,rfl⟩
      exact P.preserves a g y hy
  | step e h t =>
    change (fun x : X => (g.val * h.val) • x) '' P.exterior e =
      (fun x : X => g.val • x) '' ((fun x : X => h.val • x) '' P.exterior e)
    rw [image_image]
    congr 1
    funext x
    exact mul_smul _ _ _

/-- A prefix acts on the entire output zone of its suffix when the
whole word is shortest. The suffix need not act on an interior point. -/
private theorem action_append_mem_zone (P : Geometry A X) {a b c : V}
    (u : Word A a b) (w : Word A b c) (h : (u.append w).Shortest)
    {x : X} (hx : x ∈ w.zone P) : u.eval • x ∈ (u.append w).zone P := by
  induction u with
  | here v g =>
    rw [zone_here_append_eq_image]
    exact mem_image_of_mem _ hx
  | step e g tail ih =>
    have hh : (tail.append w).Shortest := shortest_tail e g (tail.append w) h
    have hz := ih w hh hx
    have hd := zone_avoids_backtrack P e g (tail.append w) rfl h
    have hc := P.crossing e (tail.eval • x) (fun hmem => disjoint_left.mp hd hz hmem)
    exact ⟨A.transition e • (tail.eval • x),hc,by simp only [eval,mul_smul]⟩

private def changeTarget {a b c : V} (h : a = b) (w : Word A a c) : Word A b c := h ▸ w

private theorem zone_changeTarget (P : Geometry A X) {a b c : V} (h : a = b) (w : Word A a c) :
    (changeTarget h w).zone P = w.zone P := by subst b; rfl

private abbrev lead (e : E) (g : A.group (A.origin e)) :
    Word A (A.origin e) (A.origin (A.reverse e)) := .step e g (.here _ 1)

private theorem rotated_zone_avoids (P : Geometry A X)
    (hReverse : ∀ e, A.reverse e ≠ e) (e : E) (g : A.group (A.origin e))
    {a b : V} (tail : Word A a b) (ha : a = A.origin (A.reverse e)) (hb : b = A.origin e)
    (hShort : (Word.step e g (changeTarget ha tail)).Shortest) :
    Disjoint ((tail.append (changeTarget hb.symm (lead e g))).zone P)
      (closure (P.exterior (A.reverse e))) := by
  cases tail with
  | here v h =>
    rw [zone_here_append_eq_image, zone_changeTarget]
    change Disjoint ((fun x : X => h.val • x) '' ((fun x : X => g.val • x) '' P.exterior e)) _
    rw [image_image]
    let hg : A.group (A.origin e) := ⟨h.val * g.val, (A.group _).mul_mem (hb ▸ h.property) g.property⟩
    have hImage : (fun x : X => h.val • g.val • x) = (fun x : X => hg.val • x) :=
      funext fun x => (mul_smul _ _ x).symm
    rw [hImage]
    exact P.precise e (A.reverse e) (hb.symm.trans ha) hg (Or.inl (hReverse e).symm)
  | step f h t =>
    change Disjoint ((Word.step f h t).zone P) _
    exact zone_avoids_backtrack P e g (.step f h t) ha hShort

private theorem exists_minimal_conjugate {a : V} (w : Word A a a) :
    ∃ (b : V) (v : Word A b b) (c : G), v.eval = c * w.eval * c⁻¹ ∧
      ∀ (d : V) (p : Word A d d) (k : G), p.eval = k * w.eval * k⁻¹ → v.crossings ≤ p.crossings := by
  classical
  let good (n : ℕ) := ∃ (b : V) (v : Word A b b) (c : G),
    v.eval = c * w.eval * c⁻¹ ∧ v.crossings = n
  have h : ∃ n, good n := ⟨w.crossings,a,w,1,by simp,rfl⟩
  obtain ⟨b,v,c,hv,hLen⟩ := Nat.find_spec h
  refine ⟨b,v,c,hv,?_⟩
  intro d p k hp
  rw [hLen]
  exact Nat.find_min' h ⟨d,p,k,hp,rfl⟩

private theorem finite_order_loop_eq_one (P : Geometry A X)
    (hReverse : ∀ e, A.reverse e ≠ e) (hInterior : ∀ v, (P.interior v).Nonempty)
    (hVertex : ∀ v (g : A.group v) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    {a : V} (w : Word A a a) {n : ℕ} (hn : 0 < n) (hPow : w.eval ^ n = 1) :
    w.eval = 1 := by
  obtain ⟨b,v,c,hv,hMinimal⟩ := exists_minimal_conjugate w
  let M := MulAut.conj c
  have hConj : v.eval = M w.eval := hv
  have hVPower : v.eval ^ n = 1 := by rw [hConj, ← map_pow, hPow, map_one]
  have hShort : v.Shortest := fun p hp => hMinimal b p c (hp.trans hv)
  have hV : v.eval = 1 := by
    cases v with
    | here b g =>
      have hg : g ^ n = 1 := by
        apply Subtype.ext
        simpa only [Word.eval, Subgroup.coe_pow, Subgroup.coe_one] using hVPower
      rw [hVertex b g n hn hg]
      rfl
    | step e g tail =>
      let v := Word.step e g tail
      let l := lead e g
      let rot := tail.append l
      have hOriginalEval : v.eval = l.eval * tail.eval := by simp [v,l]
      have hRotEval : rot.eval = l.eval⁻¹ * v.eval * l.eval := by
        change (tail.append l).eval = l.eval⁻¹ * v.eval * l.eval
        rw [append_eval,hOriginalEval]
        group
      have hRotShort : rot.Shortest := by
        intro p hp
        have hLen : rot.crossings = v.crossings := by
          simp only [rot,crossings_append,l,crossings,v,Nat.zero_add]
        rw [hLen]
        apply hMinimal _ p (l.eval⁻¹*c)
        rw [hp,hRotEval,hv]
        group
      have hAvoid : Disjoint (rot.zone P) (closure (P.exterior (A.reverse e))) :=
        rotated_zone_avoids P hReverse e g tail rfl rfl hShort
      have hStable (y : X) (hy : y ∈ v.zone P) : v.eval • y ∈ v.zone P := by
        have hLead : y ∈ l.zone P := hy
        have hTail := action_append_mem_zone P tail l hRotShort hLead
        have hCross := P.crossing e (tail.eval • y) (fun hz => disjoint_left.mp hAvoid hTail hz)
        exact ⟨A.transition e • (tail.eval • y),hCross,by simp only [v,eval,mul_smul]⟩
      obtain ⟨x,hx⟩ := hInterior (A.origin e)
      have hFirst : v.eval • x ∈ v.zone P := shortest_action_mem_zone P v hShort hx
      have hAll (k : ℕ) : v.eval ^ (k+1) • x ∈ v.zone P := by
        induction k with
        | zero => simpa only [Nat.zero_add,pow_one] using hFirst
        | succ k ih =>
          rw [pow_succ', mul_smul]
          exact hStable _ ih
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hAt := hAll k
      change v.eval ^ (k+1) = 1 at hVPower
      rw [hVPower,one_smul] at hAt
      exact (disjoint_left.mp (exterior_translate_disjoint P e g) hAt hx).elim
  exact M.injective (hConj.symm.trans (hV.trans (map_one M).symm))

end Word

/-- Every finite-order element of the actual generated group belongs,
up to conjugacy, to a vertex group. The nontrivial minimal cycle has
an invariant physical exterior and cannot have finite order. -/
theorem eq_one_of_generated_positive_pow_eq_one (P : Geometry A X)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    (hReverse : ∀ e, A.reverse e ≠ e) (hInterior : ∀ v, (P.interior v).Nonempty)
    (hVertex : ∀ v (g : A.group v) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (root : V) {g : G} (hg : g ∈ generated A) {n : ℕ} (hn : 0 < n) (hp : g ^ n = 1) :
    g = 1 := by
  obtain ⟨w,hw⟩ := exists_route_of_mem_generated A hConnect root root hg
  rw [← hw] at hp ⊢
  exact Word.finite_order_loop_eq_one P hReverse hInterior hVertex w hn hp

/-- There is no new torsion in the original prescribed PSL seam group. -/
theorem torsionFree_generated [MulAction WP.V5.Local.PSL2 X]
    (A : Algebra V E WP.V5.Local.PSL2) (P : Geometry A X)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    (hReverse : ∀ e, A.reverse e ≠ e) (hInterior : ∀ v, (P.interior v).Nonempty)
    (hVertex : ∀ v, WP.V5.Local.TorsionFree (A.group v)) (root : V) :
    WP.V5.Local.TorsionFree (generated A) := by
  intro g n hn hp
  apply Subtype.ext
  change g.val = 1
  exact eq_one_of_generated_positive_pow_eq_one P hConnect hReverse hInterior hVertex root
    g.property hn (congrArg (fun h : generated A => h.val) hp)

end WP.V5.Stage1.DisjointCarriers.GraphSeam

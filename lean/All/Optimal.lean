import All.Decode
namespace StripsPilot.Full.All
variable {k L m n : Nat} {s : Hub} {t f : F} {u : S}

theorem below (h : Recipe k L m s t)
    (q : Counted k L (finish k m s (trackWord t)) f) :
    ∀ j, j < L+k+6 → profile k m s t j ≤ f j := by
  have a := h.small
  have tr := (labels (by omega : 0 < k) q).1
  have d (i : Nat) := minimumTrack h.shape (cells k f) i (by
    intro j hj
    have e := tr.1 j hj
    rw [trackFinish (by omega)] at e; exact e) tr.2
  have le (i : Nat) (hi : i < k) (v : Bit) :
      profile k m s t (addr k i v) ≤ f (addr k i v) := by
    have r := (labels hi q).2
    rw [profAt hi h]
    exact Nat.le_trans (mono r.1 (d 0) v) (r.2 v)
  intro j hj
  by_cases low : j < 5
  · simpa [addr,show j ≠ 6 by omega, show j ≠ 5 by omega] using le 0 (by omega) ⟨j,by omega⟩
  by_cases mid : j < 5+k
  · have b := le (j-5) (by omega) 5
    change profile k m s t (5+(j-5)) ≤ f (5+(j-5)) at b
    rwa [show 5+(j-5)=j by omega] at b
  by_cases z : j = 5+k
  · subst j; exact le 0 (by omega) 6
  have b := d (j-(6+k))
  unfold cells at b
  rw [show 6+k+(j-(6+k))=j by omega] at b
  simpa [profile,low,mid,z] using b

theorem totals {f g : F} (le : ∀ j, j < n → f j ≤ g j) :
    total f n ≤ total g n ∧ (total f n = total g n → ∀ j, j < n → f j = g j) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,by intros; omega⟩
  | succ n ih =>
    have a := ih (fun i hi => le i (by omega))
    have b := le n (by omega)
    rw [total,total]
    refine ⟨by omega,fun e j hj => ?_⟩
    by_cases eq : j=n
    · subst j; omega
    exact a.2 (by omega) j (by omega)

theorem exactPrice (h : Recipe k L m s t) :
    Shortest (Allowed k L) (finish k m s (trackWord t)) (price k L m s t) := by
  have hk := h.small
  have lb : ∀ n, Path (Allowed k L) (finish k m s (trackWord t)) n → price k L m s t ≤ n := by
    intro n p
    obtain ⟨f,c,e⟩ := record (by omega) p
    rw [← e,← profileTotal h]
    exact (totals (below h c)).1
  obtain ⟨j,p,le⟩ := upper h
  exact ⟨(Nat.le_antisymm le (lb j p)) ▸ p,lb⟩

theorem classify (hk : 0 < k) (p : Path (Allowed k L) u n) :
    ∃ s m t, Recipe k L m s t ∧ u = finish k m s (trackWord t) := by
  obtain ⟨b,j,w,c,a,rfl⟩ := decode hk p
  exact normal c a

def MinimumFlips (k L : Nat) (u : S) (i d : Nat) :=
  (∃ f, Counted k L u f ∧ f i = d) ∧ ∀ f, Counted k L u f → d ≤ f i

/-- One vector witnesses all coordinate minima simultaneously. Every
shortest execution has that same vector on the physical addresses. -/
theorem simultaneous (hk : 0 < k) (p : Path (Allowed k L) u n) :
    ∃ f, Counted k L u f ∧ Shortest (Allowed k L) u (total f (L+k+6)) ∧
      (∀ j, j < L+k+6 → MinimumFlips k L u j (f j)) ∧
      ∀ g, Counted k L u g → total g (L+k+6) = total f (L+k+6) →
        ∀ j, j < L+k+6 → f j = g j := by
  obtain ⟨s,m,t,h,rfl⟩ := classify hk p
  have q := exactPrice h
  obtain ⟨f,c,e⟩ := record hk q.1
  have eq := (totals (below h c)).2 ((profileTotal h).trans e.symm)
  refine ⟨f,c,by rw [e]; exact q,fun j hj => ⟨⟨f,c,rfl⟩,?_⟩,?_⟩
  · intro g cg; rw [← eq j hj]; exact below h cg j hj
  · intro g cg
    exact (totals (f:=f) (g:=g) (fun j hj => by rw [← eq j hj]; exact below h cg j hj)).2 ∘ Eq.symm

theorem trackCap (h : Shape L t) :
    total t L ≤ tri L ∧ (total t L = tri L → trackWord t = word L L) := by
  let g : F := fun j => L-j
  have eq (i : Nat) (hi : i ≤ L) : total g i + tri (L-i) = tri L := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      have e := ih (by omega)
      rw [show L-i=L-(i+1)+1 by omega,tri] at e
      rw [total]; unfold g at *; omega
  have e : total g L = tri L := by simpa [tri] using eq L (by omega)
  have b := totals (n:=L) (g:=g) (fun i _ => shapeBound h i)
  refine ⟨by omega,fun d => ?_⟩
  funext i
  have a : t i = L-i := by
    by_cases hi : i<L
    · exact b.2 (by omega) i hi
    rw [h.tail i (by omega)]; omega
  simp [trackWord,word,a,Nat.min_eq_right (show L-i ≤ L by omega)]

theorem ceiling (h : Recipe k L m s t) :
    price k L m s t ≤ dist k L ∧
    (price k L m s t = dist k L → finish k m s (trackWord t) = goal k L) := by
  have a := h.small
  have b := limits h.validBase (t 0)
  have tr := trackCap h.shape
  have e := shapeBound h.shape 0
  have extra : (k-1)*val s (t 0) 5 + m ≤ (k-1)*(4*L+7) := by
    by_cases z : m=0
    · rw [z,Nat.add_zero]; exact Nat.mul_le_mul_left _ (by omega)
    have f := h.extra (by omega)
    have d := (limits (mix f.1 (t 0)).1 (t 0)).2.1
    have j := Nat.mul_le_mul_left (k-1) (show val s (t 0) 5 + 1 ≤ 4*L+7 by omega)
    rw [Nat.mul_add,Nat.mul_one] at j; omega
  have id : dist k L = 18*L+29 + (k-1)*(4*L+7) + tri L := by
    unfold dist; obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    rw [Nat.add_sub_cancel]; grind
  rw [id,price]
  refine ⟨by omega,fun eq => ?_⟩
  have g := b.2.2 (by omega)
  have z : m=0 := by
    by_cases pos : 0<m
    · have f := (h.extra pos).1
      simp [free,g,target,bits] at f
    omega
  rw [z,finish,fill_zero,tr.2 (by omega),g,show t 0=L by omega]; rfl

theorem uniqueFarthest (hk : 0 < k) (hl : 0 < L) :
    Shortest (Allowed k L) (goal k L) (dist k L) ∧
    ∀ u d, Shortest (Allowed k L) u d → d ≤ dist k L ∧ (d = dist k L ↔ u = goal k L) := by
  have main := designated_exact hk hl
  refine ⟨main,fun u d a => ?_⟩
  obtain ⟨s,m,t,h,rfl⟩ := classify hk a.1
  have q := exactPrice h
  have e := Nat.le_antisymm (a.2 _ q.1) (q.2 _ a.1)
  have b := ceiling h
  refine ⟨by omega,fun eq => b.2 (by omega),fun eq => ?_⟩
  rw [eq] at a; exact Nat.le_antisymm (a.2 _ main.1) (main.2 _ a.1)
end StripsPilot.Full.All

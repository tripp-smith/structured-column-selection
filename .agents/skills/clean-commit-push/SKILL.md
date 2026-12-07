---
name: clean-commit-push
description: Close a structured-column-selection delivery gate by cleaning artifacts, scanning for secrets, updating evidence, committing the PR branch, merging to main, and synchronizing origin. Invoke as clean-commit-push or ccp.
---

# Clean, Commit, Push

Run `ccp` after each delivery gate for an authorized PR. A delivery gate is
a checkpoint for shipping a scoped change. Build steps and post-merge checks
provide evidence for that checkpoint. A successful check alone grants no
authority to publish. Use [phase-cadence](../phase-cadence/SKILL.md) for the
repository's verification and claim rules.

1. **Inspect and organize.** Identify the checkout, branch, upstream, PR,
   and remote main before staging. Check tracked, untracked, and ignored
   paths. Keep durable evidence in its existing repository location or
   the PR receipt. Move completed local logs and generated intermediates
   to a private, ignored `.ccp/` directory. Preserve numbered copies only
   after confirming that they are scratch artifacts, for example by
   matching their bytes to Git history. Retain their relative paths under
   `.ccp/recovered/` and choose a fresh destination. Leave active caches,
   active worktrees, and unrelated source or user edits in place. Ignore
   confirmed transient paths before staging. Check the ignore rule with
   `git check-ignore`.
2. **Record the gate.** Update README, CHECKPOINT, RESEARCH, FINDINGS, and
   other documents only where the gate changes their contents. Use proved
   status for kernel-checked statements and record exact limitations.
   Keep command outcomes, source revisions, and CI links in the canonical
   PR receipt. Keep raw logs and scanner reports local. Before committing,
   run `./scripts/verify.sh` against the content being shipped.
3. **Inspect the Git index.** Stage each intended file explicitly. Use
   `git diff --cached --check`, `git diff --cached --name-status`, and
   `git ls-files -ci --exclude-standard` to identify unexpected paths.
   Check new and existing tracked paths for real env files, credentials,
   private keys, local databases, reports, and scratch artifacts. Review
   matches by filename only. Public placeholder templates must contain
   no real credentials. Scan staged content and all commits the PR
   would introduce with a redacting secret scanner, such as
   `gitleaks git --staged --redact=100 --no-banner .` and
   `gitleaks git --log-opts="origin/main..HEAD" --redact=100 --no-banner .`.
   Scan the candidate tree from a private, temporary Git archive to cover
   unchanged tracked content. Treat a scanner error or an unresolved
   finding as a publishing blocker. Review false positives without
   printing candidate values. If a real credential is already published,
   report the exposure and request the needed rotation or history-removal
   authorization.
4. **Commit and verify the PR head.** Commit all scoped changes on the PR
   branch. Confirm the committed tree and recheck the outgoing commit
   range before pushing. Push the branch and confirm the PR targets
   `main`. Wait for the required checks on the exact PR head. A changed
   source or documentation revision needs its own verification. Keep
   failed gates open and fix recoverable failures on the PR branch.
5. **Merge and synchronize.** With merge authorization and passing gates,
   merge via the normal PR workflow using the verified head SHA. If main
   or the PR head moves, inspect the new base and verify again as needed.
   GitHub's merge publishes to `origin/main`. Fetch it, fast-forward and
   check out local `main`, then run a normal `git push origin main` to
   confirm the destination. Preserve concurrent work and follow branch
   rules. Verify that local and remote main agree, the merge contains
   the reviewed changes, and post-merge CI passed. Record the merge and
   CI in the PR receipt. Store logs from the final checks under
   `.ccp/logs/` and report the commit, merge, checks, and archived paths.

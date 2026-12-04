# Installable skills

Agent skills this project ships for the tools that consume it. They are
kept in the repository so they version alongside the behaviour they
describe: when the recognizer gains a construct or the CLI changes, the
skill changes in the same commit.

These are *installable artifacts*, not something this repo loads itself.
Copy or symlink them into wherever your agent looks for skills.

## What is here

| Skill | For | Covers |
|---|---|---|
| `coq2py-extract` | anyone extracting Python from their own Coq | writing extractable definitions, the batch driver, provenance, the regeneration check, decoding the output, diagnosing a rejection |

Each skill directory holds:

- `SKILL.md` — the instructions, with YAML frontmatter naming the skill
  and saying when to use it. This is what Claude Code reads.
- `agents/openai.yaml` — the Codex-side manifest: display name, short
  description, default prompt, and whether implicit invocation is
  allowed.

## Installing

For Claude Code, copy the skill directory into either location and it
is discovered by name:

```
cp -r skills/coq2py-extract ~/.claude/skills/          # all projects
cp -r skills/coq2py-extract <yourrepo>/.claude/skills/ # one project
```

A symlink works too, and keeps the installed copy current as this
repository moves:

```
ln -s "$(pwd)/skills/coq2py-extract" ~/.claude/skills/coq2py-extract
```

For Codex, install to wherever your configuration points; the
`agents/openai.yaml` manifest travels with the directory.

## Scope

`coq2py-extract` is about *using* coq2py from another project. It is
deliberately not about developing coq2py itself — `AGENTS.md` at the
repository root covers that, including the tool-reliability rules for
editing the large, repetitive files in `coq/`.
